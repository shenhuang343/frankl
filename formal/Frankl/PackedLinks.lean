module

public import Frankl.PetalPay

/-!
# Sharing each coordinate capacity between local tests
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {t : ℝ}

lemma single_event (a : X ⊆ V) (w : 0 ≤ q) (g : 0 ≤ t)
    (h : ∀ W ⊆ X, W.Nonempty → t ≤ price q W)
    (r : Rising V H) (f : H ⊆ V.powerset) (m : ∀ Y ∈ H, ¬Disjoint Y X) :
    t * #H ≤ score X q H := by
  have e := union_sdiff_of_subset a
  have d : Disjoint X (V \ X) := disjoint_sdiff_self_right
  have u : H ⊆ box (X.powerset.erase ∅) (V \ X).powerset := by
    intro Y y
    have z : Y ∩ X ∈ X.powerset.erase ∅ := mem_erase.mpr
      ⟨fun z => m Y y (disjoint_iff_inter_eq_empty.mpr z),mem_powerset.mpr inter_subset_right⟩
    have b := box_intro z (mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (f y))
      (Subset.rfl : X ⊆ X)))
    rwa [union_comm,sdiff_union_inter] at b
  have j : SingleFace.Pays X q t (X.powerset.erase ∅) := by
    intro K s b
    have b' := s.trans (erase_subset ..)
    rw [cost_eq b' b]
    exact punctured b' b (fun v => notMem_erase _ _ (s v)) w g h
  exact one_block d (erase_subset ..) Subset.rfl j u (by rwa [e])

theorem share (a : P ⊆ V.powerset) (v : Finset α → α → ℝ) (b : Finset α → ℝ)
    (w : ∀ X ∈ P, 0 ≤ v X) (n : ∀ X ∈ P, 0 ≤ b X)
    (pay : ∀ X ∈ P, ∀ W ⊆ X, W.Nonempty → b X ≤ price (v X) W)
    (budget : ∀ i ∈ V, ∑ X ∈ P with i ∈ X, v X i ≤ q i)
    (demand : t ≤ ∑ X ∈ P, b X) :
    SingleFace.Pays V q t (hit V P) := by
  intro H o r
  have f : H ⊆ V.powerset := o.trans hit_fit
  rw [cost_eq f r]
  refine (mul_le_mul_of_nonneg_right demand (Nat.cast_nonneg _)).trans ?_
  rw [sum_mul]
  have k := sum_le_sum (s:=P) fun X x =>
    single_event (mem_powerset.mp (a x)) (w X x) (n X x) (pay X x) r f
      (fun Y y => (hit_mem.mp (o y)).2 X x)
  refine k.trans ?_
  unfold score
  rw [← incidence a (fun X i => v X i * mark i H)]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (budget _ hi) (nonneg_mark r f hi)

lemma full_budget (h : ∀ j ∈ V, #(P.filter (j ∈ ·)) ≤ 1)
    (w : 0 ≤ q) (j : α) (u : j ∈ V) : ∑ _X ∈ P.filter (j ∈ ·), q j ≤ q j := by
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (w j) (by exact_mod_cast h j u)

end Frankl.FactorCosts
