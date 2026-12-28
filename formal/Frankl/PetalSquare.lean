module

public import Frankl.PetalComparison

/-!
# A weighted lower bound from the selected set and its center
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q y c : α → ℝ} {r s : ℕ} {a : ℝ}

omit [DecidableEq α] in
lemma cauchy (w c : α → ℝ) (b : ∀ i ∈ X, 0 < y i) :
    (∑ i ∈ X, w i*c i)^2 ≤ (∑ i ∈ X, w i^2*y i)*(∑ i ∈ X, c i^2/y i) := by
  have r := sum_mul_sq_le_sq_mul_sq X (fun i => w i * Real.sqrt (y i))
    (fun i => c i / Real.sqrt (y i))
  have k (i : α) (h : i ∈ X) :
      w i * Real.sqrt (y i) * (c i / Real.sqrt (y i)) = w i*c i := by
    have p := Real.sqrt_pos.mpr (b i h)
    field_simp
  rw [sum_congr rfl k,sum_congr rfl (show ∀ i ∈ X,
    (w i*Real.sqrt (y i))^2 = w i^2*y i from
    fun i h => by rw [mul_pow,Real.sq_sqrt (b i h).le]),
    sum_congr rfl (show ∀ i ∈ X, (c i/Real.sqrt (y i))^2 = c i^2/y i from
    fun i h => by rw [div_pow,Real.sq_sqrt (b i h).le])] at r
  exact r

noncomputable def costAt (r : ℕ) (y c : α → ℝ) (X : Finset α) (i : α) :=
  den r * rate y (X.erase i) * (c i^2 / y i)

noncomputable def paid (r : ℕ) (y c : α → ℝ) (X : Finset α) (i : α) :=
  costAt r y c X i + c i^2

lemma cost_nonneg (w : 0 ≤ y) (r : ℕ) (c : α → ℝ) (X : Finset α) (i : α) :
    0 ≤ costAt r y c X i :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (price_nonneg w _)) (div_nonneg (sq_nonneg _) (w i))

lemma Core.square (f : Core y X Y j) (u : #X = r+1) (sr : 2 ≤ #X)
    (b : ∀ i ∈ X, 0 < y i) (c : α → ℝ) (h : a^2 * den #Y ≤ den r) :
    (a*(∑ i ∈ Y, c i)+c j)^2 ≤ ∑ i ∈ insert j Y, paid r y c X i := by
  let w (i : α) := if i=j then (1:ℝ) else a
  have l := insert_subset f.center f.inside
  have d : 0 ≤ rate y (X.erase j) := by
    rw [f.cost,FactorCosts.price]
    exact div_nonneg (sum_nonneg fun i h => (b i (f.inside h)).le)
      (den_pos (card_pos.mpr f.nonempty)).le
  have e : (∑ i ∈ insert j Y, w i*c i) = a*(∑ i ∈ Y, c i)+c j := by
    rw [sum_insert f.outside,add_comm,mul_sum]
    congr 1
    · exact sum_congr rfl fun i hi => by
        simp [w,show i ≠ j from fun m => f.outside (m ▸ hi)]
    simp [w]
  have p : (∑ i ∈ insert j Y, w i^2*y i) ≤ den r * rate y (X.erase j) + y j := by
    rw [sum_insert f.outside,add_comm,show w j = 1 by simp [w],one_pow,one_mul]
    refine add_le_add ?_ le_rfl
    rw [sum_congr rfl (show ∀ i ∈ Y, w i^2*y i = a^2*y i from fun i hi => by
      simp [w,show i ≠ j from fun m => f.outside (m ▸ hi)]),← mul_sum,← value y f.nonempty,
      ← f.cost,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h d
  rw [← e]
  refine (cauchy w c (fun i hi => b i (l hi))).trans
    ((mul_le_mul_of_nonneg_right p (sum_nonneg fun i hi =>
      div_nonneg (sq_nonneg _) (b i (l hi)).le)).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have g : den r * rate y (X.erase j) + y j ≤ den r * rate y (X.erase i) + y i := by
    rcases mem_insert.mp hi with rfl|x
    · exact le_rfl
    linarith only [f.offset x u sr]
  have v := b i (l hi)
  refine (mul_le_mul_of_nonneg_right g (div_nonneg (sq_nonneg (c i)) v.le)).trans_eq ?_
  rw [add_mul,mul_div_cancel₀ _ v.ne']
  rfl



def Range (c : α → ℝ) (X : Finset α) := ∀ i ∈ X, 1 ≤ c i ∧ c i ≤ 4/3

omit [DecidableEq α] in
lemma totals (v : Range c X) (f : Y ⊆ X) :
    (#Y:ℝ) ≤ ∑ i ∈ Y, c i ∧ (∑ i ∈ Y, c i) ≤ #Y*(4/3:ℝ) := by
  constructor
  · simpa using sum_le_sum (s:=Y) fun i h => (v i (f h)).1
  simpa [nsmul_eq_mul] using sum_le_sum (s:=Y) fun i h => (v i (f h)).2

lemma Core.global (f : Core y X Y j) (u : #X = r+1) (sr : 2 ≤ #X)
    (w : 0 ≤ y) (b : ∀ i ∈ X, 0 < y i) (h : a^2 * den #Y ≤ den r)
    (x : (∑ i ∈ X, c i)^2 ≤ (a*(∑ i ∈ Y, c i)+c j)^2 +
      squares c (X \ insert j Y)) :
    cross c X ≤ ∑ i ∈ X, costAt r y c X i := by
  rw [cross,sub_le_iff_le_add,squares,← sum_add_distrib]
  change (∑ i ∈ X, c i)^2 ≤ ∑ i ∈ X, paid r y c X i
  rw [← sum_sdiff (insert_subset f.center f.inside) (f:=paid r y c X),add_comm (∑ i ∈ X \ insert j Y, paid r y c X i)]
  refine x.trans (add_le_add (f.square u sr b c h) (sum_le_sum fun i _ => ?_))
  exact le_add_of_nonneg_left (cost_nonneg w _ _ _ _)

lemma Core.outside_count (f : Core y X Y j) (u : #X = r+1) :
    #Y ≤ r ∧ #(X \ insert j Y) = r-#Y := by
  have p := insert_subset f.center f.inside
  have b := card_le_card p
  rw [card_sdiff_of_subset p,card_insert_of_notMem f.outside]
  rw [card_insert_of_notMem f.outside] at b
  omega


end Frankl.DegreeBound
