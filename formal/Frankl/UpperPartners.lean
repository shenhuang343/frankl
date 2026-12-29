module

public import Frankl.OutsideTop

/-!
# Finding partners for every prescribed state of an auxiliary pair
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma System.deficit (h : System C H i j) :
    2*#(UniversalFC.drop H {i,j} \ absent H {i,j}) = 2^#C := by
  rw [card_sdiff_of_subset (absent_sub ..)]
  have t := slack_eq h.closed h.pair
  rw [h.first,h.second,add_zero] at t
  exact_mod_cast t.symm

lemma union_size (d : Disjoint X U) :
    #(U.powerset.image (X ∪ ·)) = 2^#U := by
  rw [card_image_of_injOn,card_powerset]
  intro Y y Z z p
  change X ∪ Y = X ∪ Z at p
  have t := congrArg (· ∩ U) p
  rw [union_inter_distrib_right,union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp d,
    empty_union,empty_union,inter_eq_left.mpr (mem_powerset.mp y),
    inter_eq_left.mpr (mem_powerset.mp z)] at t
  exact t

lemma different (k : Disjoint X U) (d : Disjoint U W) (v : X ∪ U ∪ W ∈ H)
    (n : X ∪ W ∉ H) : X ∪ W ∈ UniversalFC.drop H U \ absent H U := by
  refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_,v,?_⟩,fun x => n (mem_filter.mp x).1⟩
  rw [union_sdiff_distrib,union_sdiff_distrib,sdiff_self,sup_bot_eq,
    sdiff_eq_self_of_disjoint k,sdiff_eq_self_of_disjoint d.symm]

lemma Split.partners (h : Split C H i j) (a : A ⊆ C) (b : X ⊆ supportOf C)
    (d : Disjoint X (supportOf A)) (g : #C ≤ #(supportOf A)) :
    outside H (board C i j) ∪ X ∈ H := by
  let Z := outside H (board C i j)
  have y : Disjoint Z ({i,j} : Finset α) ∧ Disjoint Z (supportOf C) :=
    disjoint_union_right.mp (outside_disjoint H (board C i j))
  have f := support_sub a
  have e : Disjoint (Z ∪ X) (supportOf A) :=
    disjoint_union_left.mpr ⟨y.2.mono_right f,d⟩
  by_contra n
  have t : (supportOf A).powerset.image ((Z ∪ X) ∪ ·) ⊆
      UniversalFC.drop H {i,j} \ absent H {i,j} := by
    intro Y v
    obtain ⟨W,w,rfl⟩ := mem_image.mp v
    have p := mem_powerset.mp w
    have k := p.trans f
    apply different (disjoint_union_left.mpr ⟨y.1,h.sep.symm.mono_left b⟩) (h.sep.mono_right k)
    · have r := h.all_present (union_subset b k)
      change Z ∪ {i,j} ∪ (X ∪ W) ∈ H at r
      rwa [← union_assoc,union_right_comm Z {i,j} X] at r
    intro x
    have r := h.subtract a x
    rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint e,sdiff_eq_empty_iff_subset.mpr p,
      union_empty] at r
    exact n r
  have z := card_le_card t
  rw [union_size e] at z
  have q : 2^#C ≤ (2:ℕ)^#(supportOf A) := Nat.pow_le_pow_right (by decide) g
  have r := h.deficit
  have l : 0 < (2:ℕ)^#C := by positivity
  omega



theorem Split.high_base (h : Split C H i j) : outside H (board C i j) ∈ H := by
  have z := h.partners (A:=C) Subset.rfl (empty_subset (supportOf C)) (disjoint_empty_left _)
    (by rw [h.size Subset.rfl];omega)
  rwa [union_empty] at z

lemma Split.one_state (h : Split C H i j) (n : 2 ≤ #C) (u : U ∈ C) (w : X ⊆ U) :
    outside H (board C i j) ∪ X ∈ H := by
  apply h.partners (erase_subset U C) (w.trans (support_in u)) ((h.rest_apart u).mono_left w)
  rw [h.size (erase_subset U C),card_erase_of_mem u]
  omega


end Frankl.SharpRay
