module

public import Frankl.FourPetals

/-!
# Quadratic sufficiency for linear systems with locally comparable weights
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {y c : α → ℝ} {r : ℕ}

theorem triples (u : #X = 2+1)
    (b : ∀ i ∈ X, 0 < y i) (c : α → ℝ)
    (p : ∀ i ∈ X, rate y (X.erase i) < y i) :
    cross c X ≤ ∑ i ∈ X, costAt 2 y c X i := by
  have h : 2 ≤ #X := by omega
  obtain ⟨Y,j,f⟩ := core_exists h y
  have e := f.at_least_two p h
  obtain ⟨d,z⟩ := f.outside_count u
  have s : #Y = 2 := by omega
  have k : insert j Y = X := eq_of_subset_of_card_le (insert_subset f.center f.inside)
    (by rw [card_insert_of_notMem f.outside];omega)
  have l := f.square u h b c (a:=1) (by rw [s];simp)
  rw [one_mul,add_comm,← sum_insert f.outside,k] at l
  simp only [paid,sum_add_distrib] at l
  rw [cross,squares,sub_le_iff_le_add]
  exact l

def Nearby (c : α → ℝ) (X : Finset α) :=
  (∀ i ∈ X, 0 ≤ c i) ∧ ∀ i ∈ X, ∀ j ∈ X, 3*c i ≤ 4*c j

lemma rescale (u : #X = r+1) (a : 3 ≤ r) (w : 0 ≤ y)
    (b : ∀ i ∈ X, 0 < y i) (v : Nearby c X)
    (p : ∀ i ∈ X, rate y (X.erase i) < y i) :
    cross c X ≤ ∑ i ∈ X, costAt r y c X i := by
  obtain ⟨j,h,m⟩ := exists_min_image X c (card_pos.mp (by omega))
  rcases eq_or_lt_of_le (v.1 j h) with d|d
  · have g : ∀ i ∈ X, c i = 0 := fun i hi => by linarith only [d,v.2 i hi j h,v.1 i hi]
    rw [cross,sum_eq_zero g]
    refine le_trans ?_ (sum_nonneg fun i _ => cost_nonneg w r c X i)
    have f : 0 ≤ squares c X := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [f]
  let t (i : α) := c i / c j
  have g : Range t X := by
    intro i hi
    refine ⟨(le_div_iff₀ d).mpr ?_,(div_le_iff₀ d).mpr ?_⟩
    · simpa using m i hi
    linarith only [v.2 i hi j h]
  have f := local_bound u a w b g p
  have A : cross t X = cross c X / (c j)^2 := by
    simp only [cross,squares,t,← sum_div,div_pow,sub_div]
  have B : (∑ i ∈ X, costAt r y t X i) = (∑ i ∈ X, costAt r y c X i) / (c j)^2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by unfold costAt t;rw [div_pow];ring
  rw [A,B] at f
  exact (div_le_div_iff_of_pos_right (sq_pos_of_pos d)).mp f



lemma edge_bound (a : 3 ≤ #X) (w : 0 ≤ y) (b : ∀ i ∈ X, 0 < y i)
    (v : 4 ≤ #X → Nearby c X) (p : ∀ i ∈ X, rate y (X.erase i) < y i) :
    cross c X / den (#X-1) ≤ ∑ i ∈ X, rate y (X.erase i)*(c i^2/y i) := by
  have d : 0 < #X-1 := by omega
  rw [div_le_iff₀ (den_pos d),mul_comm, mul_sum]
  simp_rw [← mul_assoc]
  rcases eq_or_lt_of_le a with e|e
  · have g : #X-1 = 2 := by omega
    rw [g]
    exact triples e.symm b c p
  exact rescale (by omega) (by omega) w b (v (by omega)) p

lemma strict_total (v : ∃ i ∈ V, c i ≠ 0) (b : ∀ i ∈ V, 0 < y i)
    (f : ∀ i ∈ V, (∑ X ∈ P with i ∈ X, rate y (X.erase i)) < y i) :
    (∑ i ∈ V, ∑ X ∈ P with i ∈ X, rate y (X.erase i)*(c i^2/y i)) < squares c V := by
  unfold squares
  simp_rw [← sum_mul]
  apply sum_lt_sum
  · intro i hi
    have q := b i hi
    exact (mul_le_mul_of_nonneg_right (f i hi).le
      (div_nonneg (sq_nonneg _) q.le)).trans_eq (mul_div_cancel₀ _ q.ne')
  obtain ⟨i,h,t⟩ := v
  have q := b i h
  exact ⟨i,h,(mul_lt_mul_of_pos_right (f i h)
    (div_pos (sq_pos_of_ne_zero t) q)).trans_eq (mul_div_cancel₀ _ q.ne')⟩

/-- Comparison of the quadratic form with the squared norm suffices
if each edge of size at least four has weight ratio at most 4/3. -/
theorem rayleigh (p : P ⊆ V.powerset) (l : SimpleLinks V P) (v : ∃ i ∈ V, c i ≠ 0)
    (s : ∀ X ∈ P, 3 ≤ #X) (g : ∀ X ∈ P, 4 ≤ #X → Nearby c X)
    (t : squares c V ≤ ∑ X ∈ P, cross c X / den (#X-1)) : FC V P := by
  by_contra z
  obtain ⟨i,h,N⟩ := v
  obtain ⟨y,w,b,f⟩ := simultaneous p ⟨i,h⟩ l z
  have a := strict_total (c:=c) ⟨i,h,N⟩ b f
  rw [incidence p (fun X i => rate y (X.erase i)*(c i^2/y i))] at a
  apply a.not_ge
  refine t.trans (sum_le_sum fun X x => edge_bound (s X x) w (fun i hi =>
    b i (mem_powerset.mp (p x) hi)) (g X x) ?_)
  intro j hj
  exact lt_of_le_of_lt (single_le_sum
    (f:=fun X => rate y (X.erase j)) (fun _ _ => price_nonneg w _)
    (mem_filter.mpr ⟨x,hj⟩)) (f j (mem_powerset.mp (p x) hj))

theorem rayleigh_uniform (p : P ⊆ V.powerset) (l : SimpleLinks V P) (v : ∃ i ∈ V, c i ≠ 0)
    (a : 2 ≤ r) (u : Uniform P r) (g : ∀ X ∈ P, 4 ≤ #X → Nearby c X)
    (t : den r * squares c V ≤ ∑ X ∈ P, cross c X) : FC V P := by
  refine rayleigh p l v (fun X x => by have := u X x;omega) g ?_
  rw [sum_congr rfl (show ∀ X ∈ P, cross c X / den (#X-1) = cross c X / den r from
    fun X x => by rw [u X x,Nat.add_sub_cancel]),← sum_div,
    le_div_iff₀ (den_pos (show 0 < r by omega)),mul_comm]
  exact t


end Frankl.DegreeBound
