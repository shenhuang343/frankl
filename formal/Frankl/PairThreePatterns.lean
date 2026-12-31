module

public import Frankl.PairThreeDifference

/-!
# Only two patterns can have many omissions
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

lemma Core.fixed_member (c : Core V A f D U) (hk : k₀ ∈ V \ U) (x : X ⊆ V) (k : k₀ ∈ X) :
    X ∈ D := by
  by_contra h
  exact fixed_absent c.cut.fit (mem_sdiff.mp hk).1 (c.support.fixed k₀ hk)
    (mem_sdiff.mpr ⟨mem_powerset.mpr x,h⟩) k

lemma Chosen.spans (c : Chosen V A f D U i E) (hj : j ∈ U) (hk : k₀ ∈ V \ U)
    (n : k₀ ≠ i) :
    part (U.erase j) (insert j {k₀}) (combined V D i E) = (U.erase j).powerset := by
  apply Subset.antisymm (part_fit ..)
  intro Y y
  have b := (mem_powerset.mp y).trans (erase_subset j U)
  have a : insert j {k₀} ∪ Y ⊆ V := union_subset
    (insert_subset (c.support.sub hj) (singleton_subset_iff.mpr (mem_sdiff.mp hk).1))
    (b.trans c.support.sub)
  have h := c.fixed_member hk a (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
  have o : i ∉ insert j {k₀} ∪ Y := by
    have u : i ≠ j := fun e => c.off (e.symm ▸ hj)
    have v : i ∉ Y := fun g => c.off (b g)
    simp [u,Ne.symm n,v]
  exact part_mem.mpr ⟨mem_powerset.mp y,mem_union_left _
    (mem_face₀.mpr ⟨subset_erase.mpr ⟨a,o⟩,h⟩)⟩

lemma erase_free (V : Finset α) (hj : j ∈ U) :
    V \ U ⊆ V.erase j :=
  subset_erase.mpr ⟨sdiff_subset,fun h => (mem_sdiff.mp h).2 hj⟩

theorem Chosen.minor (c : Chosen V A f D U i E) (hj : j ∈ U) (v : Side V A j G)
    (x : X ⊆ V \ U) (a : X ≠ ∅) (b : X ≠ {i}) :
    lack (U.erase j) (part (U.erase j) X G) ≤ 1/48 := by
  have m : ∃ k₀ ∈ X, k₀ ≠ i := by
    by_contra! h
    have y : X ⊆ {i} := fun k hk => mem_singleton.mpr (h k hk)
    obtain ⟨k,l⟩ := ne_empty_iff_nonempty.mp a
    exact b (Subset.antisymm y (singleton_subset_iff.mpr ((h k l) ▸ l)))
  obtain ⟨k,hk,n⟩ := m
  have y : {k} ⊆ X := singleton_subset_iff.mpr hk
  have g := c.restrict hj v (y.trans x)
  rw [c.spans hj (x hk) n,lack_cube,zero_add] at g
  have t := part_grow (erase_subset_erase j c.support.sub) v.cut y (x.trans (erase_free V hj))
  exact (lack_mono _ t).trans (g.trans c.rest)

lemma Chosen.critical (c : Chosen V A f D U i E) (hj : j ∈ U) (v : Side V A j G) :
    lack (U.erase j) (part (U.erase j) {i} G) ≤
      lack U (face₀ U E)+residue V A D i E := by
  have z := c.restrict hj v (singleton_subset_iff.mpr c.fixed)
  apply z.trans
  apply add_le_add_left
  have a : Cut U (face₀ U E) := by
    refine ⟨filter_subset ..,?_⟩
    intro X x k hk
    obtain ⟨l,h⟩ := mem_face₀.mp x
    have b : U ⊆ V.erase i := subset_erase.mpr ⟨c.support.sub,c.off⟩
    exact mem_face₀.mpr ⟨insert_subset hk l,c.tight.cut.rises _ h k (b hk)⟩
  have b : face₁ j (U.erase j) (face₀ U E) ⊆
      part (U.erase j) (insert j {i}) (combined V D i E) := by
    intro Y y
    obtain ⟨l,h⟩ := mem_face₁.mp y
    refine part_mem.mpr ⟨l,mem_union_right _ (mem_image.mpr ⟨insert j Y,(mem_face₀.mp h).2,?_⟩)⟩
    rw [insert_union,singleton_union,insert_comm]
  apply (lack_mono _ b).trans
  rw [(sections a.fit hj).2]
  exact sub_le_self _ (positive a.fit a.rises hj)


end Frankl.PairThree
