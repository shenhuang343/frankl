module

public import Frankl.MiddleTags

/-!
# Using the same copy labels with different tags
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : α → CubeFamily α} {c : α → ℕ} {L M : Finset α} {r s b : ℕ}

theorem encode (t : ∀ i ∈ V, Simple V P i (T i)) (a : A ⊆ V.powerset) (k : Joined A)
    (u : ∀ i ∈ V, A ⊆ T i) (d : Disjoint V W) (e : Disjoint (V ∪ W) M)
    (h : 0 < r) (l : #V ≤ (#M).choose r) (w : ∀ i ∈ V, c i ≤ 2^#W) :
    ∃ F ⊆ (V ∪ W ∪ M).powerset, Joined F ∧ A ⊆ F ∧
      ∀ j ∈ V, mark j F = mark j A + ∑ i ∈ V, (c i:ℝ)*mark j (T i) := by
  obtain ⟨D,G,g,f⟩ := middle_tags h l
  choose! C m y n using fun i hi => copy_count W (w i hi)
  let R := fun i => box (T i) (C i)
  have fit : ∀ i ∈ V, R i ⊆ (V ∪ W).powerset := fun i hi => box_fit (t _ hi).fit (m i hi)
  have o : A ⊆ (V ∪ W).powerset := fun _ x =>
    mem_powerset.mpr ((mem_powerset.mp (a x)).trans subset_union_left)
  have z : ∀ i ∈ V, Stable A (R i) :=
    fun i hi => copy_stable (u _ hi) (t i hi).closed (y i hi)
  refine ⟨_,merge_fit g o fit,merge_joined g o k fit z,
    fun _ x => mem_union_left _ (mem_union_left _ x),fun j hj => ?_⟩
  rw [merge_mark g e o fit (mem_union_left W hj)]
  refine congrArg (mark j A + ·) (sum_congr rfl fun i hi => ?_)
  rw [f _ hi,Nat.cast_one,one_mul]
  unfold R
  rw [box_mark d (t i hi).fit (m i hi) hj,n i hi]

theorem encode_on (t : ∀ i ∈ V, Simple V P i (T i)) (a : A ⊆ V.powerset) (k : Joined A)
    (u : ∀ i ∈ V, A ⊆ T i) (v : V ⊆ L) (n : #V + (b+s) ≤ #L)
    (h : 0 < r) (l : #V ≤ s.choose r) (w : ∀ i ∈ V, c i ≤ 2^b) :
    ∃ F ⊆ L.powerset, Joined F ∧ A ⊆ F ∧
      ∀ j ∈ V, mark j F = mark j A + ∑ i ∈ V, (c i:ℝ)*mark j (T i) := by
  obtain ⟨W,q,p⟩ := exists_subset_card_eq (show b ≤ #(L \ V) by
    rw [card_sdiff_of_subset v];omega)
  have d : Disjoint V W := (disjoint_sdiff (t:=L)).mono_right q
  have o : V ∪ W ⊆ L := union_subset v (q.trans sdiff_subset)
  obtain ⟨M,y,m⟩ := exists_subset_card_eq (show s ≤ #(L \ (V ∪ W)) by
    rw [card_sdiff_of_subset o,card_union_of_disjoint d,p];omega)
  have e : Disjoint (V ∪ W) M := (disjoint_sdiff (t:=L)).mono_right y
  obtain ⟨F,i,j,x,z⟩ := encode (c:=c) t a k u d e h (by rw [m];exact l) (by rw [p];exact w)
  exact ⟨F,fun _ r => mem_powerset.mpr ((mem_powerset.mp (i r)).trans
    (union_subset o (y.trans sdiff_subset))),j,x,z⟩

end Frankl.SmallExtension
