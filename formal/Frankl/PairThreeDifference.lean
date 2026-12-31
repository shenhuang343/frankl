module

public import Frankl.PairThreeExpand

/-!
# The change of missing fraction under restriction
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

lemma part_card (d : Disjoint U X) (a : A ⊆ B) :
    #(part U X B) + #A ≤ #(part U X A) + #B := by
  have k : #(part U X B \ part U X A) ≤ #(B \ A) := by
    refine card_le_card_of_injOn (fun Y => X ∪ Y) ?_ ?_
    · intro Y y
      obtain ⟨l,r⟩ := mem_sdiff.mp y
      obtain ⟨m,n⟩ := part_mem.mp l
      exact mem_sdiff.mpr ⟨n,fun h => r (part_mem.mpr ⟨m,h⟩)⟩
    intro Y y Z z e
    have h := (part_mem.mp (mem_sdiff.mp y).1).1
    have j := (part_mem.mp (mem_sdiff.mp z).1).1
    change X ∪ Y = X ∪ Z at e
    rw [union_comm,union_comm X] at e
    exact (pair_left d h Subset.rfl).symm.trans
      ((congrArg (· ∩ U) e).trans (pair_left d j Subset.rfl))
  have f := card_sdiff_add_card_eq_card (part_mono U X a)
  have g := card_sdiff_add_card_eq_card a
  omega

theorem part_difference (d : Disjoint U X) (a : A ⊆ B) (e : #V = #U+4) :
    lack U (part U X A) ≤ lack U (part U X B)+16*(lack V A-lack V B) := by
  have k : (#(part U X B) : ℝ) + #A ≤ #(part U X A) + #B := by
    exact_mod_cast part_card d a
  unfold lack QuarterFC.level
  rw [e,pow_add]
  field_simp
  linarith only [k]

lemma side_part (c : Side V A j G) (x : X ⊆ V) (u : U ⊆ V) (o : j ∉ X) :
    part (U.erase j) (insert j X) A ⊆ part (U.erase j) X G := by
  intro Y y
  obtain ⟨l,h⟩ := part_mem.mp y
  rw [insert_union] at h
  have a : X ∪ Y ⊆ V.erase j := union_subset (subset_erase.mpr ⟨x,o⟩)
    (l.trans (erase_subset_erase _ u))
  exact part_mem.mpr ⟨l,c.contains (mem_face₁.mpr ⟨a,h⟩)⟩

lemma Core.dim (c : Core V A f D U) (hj : j ∈ U) : #V = #(U.erase j)+4 := by
  have x := card_sdiff_add_card_eq_card c.support.sub
  have y := c.count
  have g := card_insert_of_notMem (notMem_erase j U)
  rw [insert_erase hj] at g
  omega

theorem Chosen.restrict (c : Chosen V A f D U i E) (hj : j ∈ U) (v : Side V A j G)
    (x : X ⊆ V \ U) :
    lack (U.erase j) (part (U.erase j) X G) ≤
      lack (U.erase j) (part (U.erase j) (insert j X) (combined V D i E))+residue V A D i E := by
  have a : j ∉ X := fun g => (mem_sdiff.mp (x g)).2 hj
  have b := side_part v (x.trans sdiff_subset) c.support.sub a
  have d : Disjoint (U.erase j) (insert j X) := by
    rw [disjoint_insert_right]
    exact ⟨notMem_erase j U,disjoint_sdiff.mono (erase_subset ..) x⟩
  exact (lack_mono _ b).trans (part_difference d c.inside_stack (c.dim hj))


end Frankl.PairThree
