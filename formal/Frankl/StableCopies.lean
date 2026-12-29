module

public import Frankl.CommonDrop

/-!
# Compressing arbitrary stable layers using common labels
-/

@[expose] public section
namespace Frankl.SignedFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces AtomFC Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {β : Type*} {J : Finset β} {T D : β → CubeFamily α} {m : β → ℕ}
  {L M : Finset α} {r b s : ℕ}

lemma copy_test (c : Stable A B) (k : Joined C) :
    Stable A (box B C) := by
  refine ⟨box_closed c.1 k,fun Z z U u => ?_⟩
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim z
  rw [union_right_comm]
  exact box_intro (c.2 _ x _ u) y

theorem code_layers (a : A ⊆ V.powerset) (k : Joined A)
    (t : ∀ i ∈ J, T i ⊆ V.powerset ∧ Stable A (T i))
    (d : Disjoint V W) (e : Disjoint (V ∪ W) M)
    (h : 0 < r) (l : #J ≤ (#M).choose r) (w : ∀ i ∈ J, m i ≤ 2^#W) :
    ∃ F ⊆ (V ∪ W ∪ M).powerset, Joined F ∧ F ∩ V.powerset = A ∧
      ∀ j ∈ V, bias F j = bias A j + ∑ i ∈ J, (m i:ℤ)*bias (T i) j := by
  obtain ⟨D,G,g,f⟩ := middle_tags h l
  choose! C y u n using fun i hi => copy_count W (w i hi)
  let R := fun i => box (T i) (C i)
  have fit : ∀ i ∈ J, R i ⊆ (V ∪ W).powerset :=
    fun i hi => box_fit (t _ hi).1 (y i hi)
  have o : A ⊆ (V ∪ W).powerset := a.trans (powerset_mono.mpr subset_union_left)
  have z : ∀ i ∈ J, Stable A (R i) :=
    fun i hi => copy_test (t _ hi).2 (u i hi)
  refine ⟨_,merge_fit g o fit,merge_joined g o k fit z,
    merge_exact g e subset_union_left a fit,fun j hj => ?_⟩
  suffices (bias (mergeRows (V ∪ W) J A G R D) j:ℝ) =
      ↑(bias A j + ∑ i ∈ J, (m i:ℤ)*bias (T i) j) by exact_mod_cast this
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, to_mark]
  rw [merge_mark g e o fit (mem_union_left W hj)]
  refine congrArg (mark j A + ·) (sum_congr rfl fun i hi => ?_)
  rw [f _ hi,Nat.cast_one,one_mul]
  unfold R
  rw [box_mark d (t i hi).1 (y i hi) hj,n i hi]

theorem stable_layers (a : A ⊆ V.powerset) (k : Joined A)
    (t : ∀ i ∈ J, T i ⊆ V.powerset ∧ Stable A (T i))
    (v : V ⊆ L) (n : #V + (b+s) ≤ #L)
    (h : 0 < r) (l : #J ≤ s.choose r) (w : ∀ i ∈ J, m i ≤ 2^b) :
    ∃ F ⊆ L.powerset, Joined F ∧ F ∩ V.powerset = A ∧
      ∀ j ∈ V, bias F j = bias A j + ∑ i ∈ J, (m i:ℤ)*bias (T i) j := by
  obtain ⟨W,q,p⟩ := exists_subset_card_eq (show b ≤ #(L \ V) by
    rw [card_sdiff_of_subset v];omega)
  have d : Disjoint V W := (disjoint_sdiff (t:=L)).mono_right q
  have o : V ∪ W ⊆ L := union_subset v (q.trans sdiff_subset)
  obtain ⟨M,y,z⟩ := exists_subset_card_eq (show s ≤ #(L \ (V ∪ W)) by
    rw [card_sdiff_of_subset o,card_union_of_disjoint d,p];omega)
  have e : Disjoint (V ∪ W) M := (disjoint_sdiff (t:=L)).mono_right y
  obtain ⟨F,i,j,x,z⟩ := code_layers (m:=m) a k t d e h (by rw [z];exact l)
    (by rw [p];exact w)
  exact ⟨F,i.trans (powerset_mono.mpr (union_subset o (y.trans sdiff_subset))),j,x,z⟩

end Frankl.SignedFC
