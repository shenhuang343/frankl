module

public import Frankl.CutTransfer

/-!
# The entry cost for truncated generator weights
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {E : α → CubeFamily α} {u v : ℕ} {t γ : ℝ}

noncomputable def defect (V : Finset α) (A : CubeFamily α) (E : α → CubeFamily α)
    (t : ℝ) (Y : Finset α) : ℝ :=
  ∑ j ∈ V, if Y ∈ E j then paid A t Y else 0

theorem cut_event (t : ℝ) (c : Closed A) (s : Admits V E u v) (hj : j ∈ V) :
    (u:ℝ)*(∑ y ∈ V.powerset, if y ∈ E j then paid A t y else 0) ≤
      (v:ℝ)*∑ i ∈ V, ∑ y ∈ V.powerset, (enter (E j) y i:ℝ) * paid A t (insert i y) := by
  obtain ⟨sub,rise,size⟩ := s j hj
  have a := weighted_cut sub rise size (fun y => if y ∈ E j then paid A t y else 0)
    (fun y _ => by split <;> [exact paid_nonneg _ _ _; exact le_rfl])
    (fun y _ h => by by_contra g; simp [g] at h)
  rw [incoming_weight (paid A t) (fun _ _ => paid_nonneg _ _ _) (fun y _ i _ => paid_decreases c t y i)] at a
  have h : (V.erase j).powerset ⊆ V.powerset :=
    fun _ hy => mem_powerset.mpr ((mem_powerset.mp hy).trans (erase_subset ..))
  rw [sum_subset h (fun y _ hy => ite_eq_right (fun z => hy (sub z)) :
    ∀ y ∈ V.powerset, y ∉ (V.erase j).powerset → (if y ∈ E j then paid A t y else 0) = 0),
    sum_comm (s := (V.erase j).powerset)] at a
  have p (i : α) (y : Finset α) : 0 ≤ (enter (E j) y i:ℝ) * paid A t (insert i y) :=
    mul_nonneg (Nat.cast_nonneg _) (paid_nonneg _ _ _)
  apply a.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset j V)
    fun i _ _ => sum_nonneg fun y _ => p i y)
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg h fun y _ _ => p i y

theorem cut_entry (t : ℝ) (c : Closed A) (s : Admits V E u v) :
    (u:ℝ)*(∑ y ∈ V.powerset, defect V A E t y) ≤ (v:ℝ)*∑ i ∈ V, ∑ y ∈ V.powerset, receipt V A E t y i := by
  unfold defect receipt
  rw [sum_comm,mul_sum]
  refine (sum_le_sum fun _ hj => cut_event t c s hj).trans_eq ?_
  rw [← mul_sum,sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

noncomputable def varSum (V : Finset α) (f : Finset α → ℝ) :=
  ∑ i ∈ V, ∑ Y ∈ V.powerset, (f Y-f (insert i Y))

lemma payment (c : Closed A) (m : Matches V A E) (a : A ⊆ V.powerset)
    (s : Admits V E u v) (vp : 0 < v) (ht : 0 ≤ t) :
    2*((u:ℝ)/v)*∑ Y ∈ V.powerset, defect V A E t Y ≤ varSum V (cut A t) := by
  have z := sum_nonneg (s:=V) fun i _ => cut_direction c m a ht i
  have p : 0 < (v:ℝ) := by exact_mod_cast vp
  have y := cut_entry t c s
  simp only [net,sum_sub_distrib,← mul_sum] at z
  have k := mul_nonneg p.le z
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  apply (div_le_iff₀ p).mpr
  unfold varSum
  simp only [sum_sub_distrib]
  linarith only [k,y]

lemma defect_eq (m : Matches V A E) (h : A ⊆ V.powerset)
    (x : X ∈ A) (g : Y ∈ gens A X) (t : ℝ) :
    defect V A E t Y = (#(X \ Y):ℝ) * paid A t Y := by
  have sub : X \ Y ⊆ V := sdiff_subset.trans (mem_powerset.mp (h x))
  rw [← count_mem sub]
  exact sum_congr rfl fun j hj => by simp only [m j hj X x Y g]

noncomputable def unpaid (t γ : ℝ) (j : ℕ) := (1-γ*tau (t*j))*omissions j

lemma tau_bounds (u : ℝ) : 0 ≤ tau u ∧ tau u ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right ..),min_le_left ..⟩

theorem remaining (m : Matches V A E) (a : A ⊆ V.powerset) (t : ℝ)
    (_p : 0 ≤ γ) (q : γ ≤ 1) :
    2*(∑ Y ∈ V.powerset, missing V A E Y) -
      2*γ*(∑ Y ∈ V.powerset, defect V A E t Y) ≤
      ∑ X ∈ A, unpaid t γ #(gens A X) := by
  rw [by_class a _ (fun _ z => by simp [missing,absent z]),
    by_class a (defect V A E t) (fun _ z => by simp [defect,paid_zero t (absent z)]),
    mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro X x
  have g : 0 < (#(gens A X):ℝ) := by exact_mod_cast gen_pos A X
  have b : (∑ Y ∈ gens A X, (#(X \ Y):ℝ)) ≤ Frankl.F #(gens A X) := by
    exact_mod_cast ClassAverage.holes A X
  have l := mul_le_mul q (tau_bounds (t*#(gens A X))).2 (tau_bounds _).1 zero_le_one
  have u := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (show γ*tau (t*#(gens A X)) ≤ 1 by rwa [one_mul] at l))
  rw [sum_congr rfl (fun Y h => (missing_eq m a x h).trans
      (congrArg ((#(X \ Y):ℝ) * ·) (value x h))),
    sum_congr rfl (fun Y h => (defect_eq m a x h t).trans
      (congrArg ((#(X \ Y):ℝ) * ·) (paid_value x h t))),← sum_mul,← sum_mul,unpaid,omissions]
  field_simp
  rw [mul_comm t] at u
  linarith only [u]

end Frankl.Truncation
