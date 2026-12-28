module

public import Frankl.AvoidLoss

/-!
# Bounding a coordinate bias under several hitting conditions
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma bias_arithmetic {b z m R : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hm : z < m) (hr : 1 < R) (p : R*z ≤ m-b) :
    (b+z)/(m-z) ≤ b/m + 1/(R-1) := by
  have a : 0 < m := hz.trans_lt hm
  have d : 0 < R-1 := sub_pos.mpr hr
  have e : 0 < m-z := sub_pos.mpr hm
  field_simp
  linarith only [mul_le_mul_of_nonneg_right p (add_nonneg a.le hb),sq_nonneg b,
    mul_nonneg hz hb]

lemma hits_free (jv : j ∈ V) (z : ∀ W ∈ P, j ∉ W) : mark j (hit V P) = 0 := by
  rw [← edges jv hit_fit (hit_rising V P)]
  apply sum_eq_zero
  intro X x
  have k : insert j X ∈ hit V P → X ∈ hit V P := by
    intro a
    exact hit_mem.mpr ⟨mem_powerset.mp x,fun T t g => (hit_mem.mp a).2 T t
      (disjoint_insert_left.mpr ⟨z T t,g⟩)⟩
  by_cases o : insert j X ∈ hit V P
  · simp [enter,o,k o]
  simp [enter,o]

noncomputable def rate (V : Finset α) (P : CubeFamily α) (j : α) :=
  mark j (hit V P) / #(hit V P)

noncomputable def toll (W : Finset α) (j : α) : ℝ :=
  if j ∈ W then 1/((2:ℝ)^#W-1) else 0

lemma step_bias (a : P ⊆ V.powerset) (e : ∅ ∉ P) (h : j ∈ W) (s : W ⊆ V) :
    rate V (insert W P) j ≤ rate V P j + toll W j := by
  have k := hit_nonempty (insert_subset (mem_powerset.mpr s) a)
    (show ∅ ∉ insert W P by
      rw [mem_insert]
      exact not_or.mpr ⟨(ne_empty_iff_nonempty.mpr ⟨j,h⟩).symm,e⟩)
  have m : (#(hit V (insert W P)):ℝ) + #(miss (hit V P) W) = #(hit V P) := by
    rw [hit_remove]
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset (fun X => Disjoint X W) (hit V P))
  have g : 0 < (#(hit V (insert W P)):ℝ) := by exact_mod_cast card_pos.mpr k
  rw [rate,rate,toll,ite_eq_left h,loss_identity h,eq_sub_of_add_eq m]
  exact bias_arithmetic (nonneg_mark (hit_rising V P) hit_fit (s h)) (Nat.cast_nonneg _)
    (by linarith only [m,g]) (one_lt_pow₀ (by norm_num)
      (ne_of_gt (card_pos.mpr ⟨j,h⟩))) (loss_bound (hit_rising V P) hit_fit s h)

theorem rate_bound (a : P ⊆ V.powerset) (e : ∅ ∉ P) (h : j ∈ V) :
    rate V P j ≤ ∑ W ∈ P, toll W j := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases z : ∀ W ∈ P, j ∉ W
    · rw [rate,hits_free h z,zero_div]
      exact le_of_eq (sum_eq_zero fun W w => by simp [toll,z W w]).symm
    push Not at z
    obtain ⟨W,w,t⟩ := z
    have p := (erase_subset W P).trans a
    have b : ∅ ∉ P.erase W := fun x => e (mem_of_mem_erase x)
    have o := ih _ (erase_ssubset w) p b
    have g := step_bias p b t (mem_powerset.mp (a w))
    rw [insert_erase w] at g
    rw [← sum_erase_add _ _ w]
    exact g.trans (add_le_add_left o _)

end Frankl.FactorCosts
