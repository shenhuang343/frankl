module

public import Frankl.CodedWitness

/-!
# Realizing a list of tests with the prescribed internal family
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β : Type*} {J : Finset β} {T D : β → CubeFamily α} {m : β → ℕ}
  {L M : Finset α} {r b s : ℕ}

lemma merge_exact (g : Traces J M D B) (d : Disjoint U M) (v : V ⊆ U)
    (a : A ⊆ V.powerset) (t : ∀ i ∈ J, T i ⊆ U.powerset) :
    mergeRows U J A B T D ∩ V.powerset = A := by
  have l := powerset_mono.mpr v
  ext X
  constructor
  · intro x
    obtain ⟨e,f⟩ := mem_inter.mp x
    rcases mem_union.mp e with h|h
    · rcases mem_union.mp h with z|z
      · exact z
      obtain ⟨i,hi,w⟩ := mem_biUnion.mp z
      exact (disjoint_left.mp (empty_disjoint d l (t i hi) (g.sub _ hi) (g.fresh _ hi)) f w).elim
    exact (disjoint_left.mp (empty_disjoint d l Subset.rfl g.fit g.out) f h).elim
  intro x
  exact mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ x),a x⟩

theorem encode_exact (a : A ⊆ V.powerset) (k : Joined A)
    (t : ∀ i ∈ J, T i ⊆ V.powerset ∧ Joined (T i) ∧ A ⊆ T i)
    (d : Disjoint V W) (e : Disjoint (V ∪ W) M)
    (h : 0 < r) (l : #J ≤ (#M).choose r) (w : ∀ i ∈ J, m i ≤ 2^#W) :
    ∃ F ⊆ (V ∪ W ∪ M).powerset, Joined F ∧ F ∩ V.powerset = A ∧
      ∀ j ∈ V, mark j F = mark j A + ∑ i ∈ J, (m i:ℝ)*mark j (T i) := by
  obtain ⟨D,G,g,f⟩ := middle_tags h l
  choose! C y u n using fun i hi => copy_count W (w i hi)
  let R := fun i => box (T i) (C i)
  have fit : ∀ i ∈ J, R i ⊆ (V ∪ W).powerset :=
    fun i hi => box_fit (t _ hi).1 (y i hi)
  have o : A ⊆ (V ∪ W).powerset := a.trans (powerset_mono.mpr subset_union_left)
  have z : ∀ i ∈ J, Stable A (R i) :=
    fun i hi => copy_stable (t _ hi).2.2 (t _ hi).2.1 (u i hi)
  refine ⟨_,merge_fit g o fit,merge_joined g o k fit z,
    merge_exact g e subset_union_left a fit,fun j hj => ?_⟩
  rw [merge_mark g e o fit (mem_union_left W hj)]
  refine congrArg (mark j A + ·) (sum_congr rfl fun i hi => ?_)
  rw [f _ hi,Nat.cast_one,one_mul]
  unfold R
  rw [box_mark d (t i hi).1 (y i hi) hj,n i hi]

theorem encode_fixed (a : A ⊆ V.powerset) (k : Joined A)
    (t : ∀ i ∈ J, T i ⊆ V.powerset ∧ Joined (T i) ∧ A ⊆ T i)
    (v : V ⊆ L) (n : #V + (b+s) ≤ #L)
    (h : 0 < r) (l : #J ≤ s.choose r) (w : ∀ i ∈ J, m i ≤ 2^b) :
    ∃ F ⊆ L.powerset, Joined F ∧ F ∩ V.powerset = A ∧
      ∀ j ∈ V, mark j F = mark j A + ∑ i ∈ J, (m i:ℝ)*mark j (T i) := by
  obtain ⟨W,q,p⟩ := exists_subset_card_eq (show b ≤ #(L \ V) by
    rw [card_sdiff_of_subset v];omega)
  have d : Disjoint V W := (disjoint_sdiff (t:=L)).mono_right q
  have o : V ∪ W ⊆ L := union_subset v (q.trans sdiff_subset)
  obtain ⟨M,y,z⟩ := exists_subset_card_eq (show s ≤ #(L \ (V ∪ W)) by
    rw [card_sdiff_of_subset o,card_union_of_disjoint d,p];omega)
  have e : Disjoint (V ∪ W) M := (disjoint_sdiff (t:=L)).mono_right y
  obtain ⟨F,i,j,x,z⟩ := encode_exact (m:=m) a k t d e h (by rw [z];exact l)
    (by rw [p];exact w)
  exact ⟨F,i.trans (powerset_mono.mpr (union_subset o (y.trans sdiff_subset))),j,x,z⟩

end Frankl.AtomFC
