module

public import Frankl.PairThreeSum

/-!
# A combined bound on the auxiliary cost at an exterior coordinate
-/

@[expose] public section
namespace Frankl.PairThree
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma Chosen.minor_pay (c : Chosen V A f D U i E) (hj : j ∈ U) (v : Side V A j G)
    (X) (x : X ⊆ V \ U) (a : X ≠ ∅) (b : X ≠ {i}) :
    portion (U.erase j) G f X ≤ (50*(#X:ℝ)-117)*lack (U.erase j) (part (U.erase j) (V \ U) G) := by
  have d := part_cut (erase_subset_erase j c.support.sub) v.cut X
  have h := x_six d.profile (c.minor hj v x a b)
  have q := c.part_bound v x
  apply le_trans (b:=(50*(#X:ℝ)-117)*lack (U.erase j) (part (U.erase j) X G))
  · change 6*lack (U.erase j) (part (U.erase j) X G) ≤ _ at h
    linarith only [h,q]
  by_cases e : X = V \ U
  · rw [e]
  have k := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨x,e⟩)
  rw [c.count] at k
  have r : (#X : ℝ) ≤ 2 := by exact_mod_cast (show #X ≤ 2 by omega)
  have u := part_grow (erase_subset_erase j c.support.sub) v.cut x (erase_free V hj)
  exact mul_le_mul_of_nonpos_left (lack_mono _ u) (by linarith only [r])

lemma erase_layout (u : U ⊆ V) (hj : j ∈ U) :
    Disjoint (V \ U) (U.erase j) ∧ (V \ U) ∪ U.erase j = V.erase j := by
  refine ⟨disjoint_sdiff.symm.mono_right (erase_subset ..),?_⟩
  ext a
  simp only [mem_union,mem_sdiff,mem_erase]
  constructor
  · rintro (⟨av,au⟩|⟨aj,au⟩)
    · exact ⟨fun e => au (e.symm ▸ hj),av⟩
    exact ⟨aj,u au⟩
  rintro ⟨l,b⟩
  by_cases g : a ∈ U
  · exact .inr ⟨l,g⟩
  exact .inl ⟨b,g⟩

theorem Chosen.exterior_test (c : Chosen V A f D U i E) (hj : j ∈ U) (v : Side V A j G)
    (k : portion (U.erase j) G f {i} ≤ 66*r) :
    8*net (V.erase j) G f (99-deficit V U f) ≤ 24+66*r := by
  obtain ⟨a,h⟩ := erase_layout c.support.sub hj
  have g := net_total a h v.cut f (99-deficit V U f)
  rw [c.count,show (2:ℝ)^3=8 by norm_num,
    show 99-deficit V U f-(∑ j ∈ V \ U, f j) = 24 by unfold deficit;ring] at g
  rw [g]
  exact sum_patterns c.count c.fixed (lack_bounds (part_fit ..)).1 _
    (c.empty_part v) k (c.minor_pay hj v)


end Frankl.PairThree
