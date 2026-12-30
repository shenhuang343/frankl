module

public import Frankl.OverlapInverse
public import Frankl.CopyLabels

/-!
# Making an arbitrary number of tags from a small block of labels
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α}

structure Varies (Z U : Finset α) (A : CubeFamily α) : Prop extends Valid Z A where
  common : ∀ X ∈ A, Z \ U ⊆ X

lemma Varies.meet (a : Varies Z U A) (b : Varies Z V C) (d : Disjoint U V) : Meet Z A C := by
  intro X x Y y
  refine Subset.antisymm (union_subset (a.fit X x) (b.fit Y y)) ?_
  intro i h
  by_cases j : i ∈ U
  · exact mem_union_right _ (b.common Y y (mem_sdiff.mpr ⟨h,disjoint_left.mp d j⟩))
  exact mem_union_left _ (a.common X x (mem_sdiff.mpr ⟨h,j⟩))

lemma on_block (Z : Finset α) (x : X ⊆ U) : (Z \ U ∪ X) ∩ U = X := by
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp sdiff_disjoint,
    inter_eq_left.mpr x,empty_union]

def encode (Z U : Finset α) (D : CubeFamily α) :=
  (D.erase U).image (fun T => Z \ U ∪ T)

lemma encode_valid (s : U ⊆ Z) (w : #U < #Z) {D : CubeFamily α}
    (f : D ⊆ U.powerset) (c : Joined D) (top : U ∈ D) :
    Varies Z U (encode Z U D) ∧ #(encode Z U D) = #D-1 := by
  let M := (D.erase U).image (fun T => Z \ U ∪ T)
  have h (Y) (y : Y ∈ D.erase U) := mem_powerset.mp (f (mem_of_mem_erase y))
  have l : #M = #(D.erase U) := by
    apply card_image_of_injOn
    intro P p Q q b
    simpa only [on_block Z (h P p),on_block Z (h Q q)] using congrArg (· ∩ U) b
  have v (T) (t : T ∈ M) : Z \ U ⊆ T := by
    obtain ⟨Y,_,rfl⟩ := mem_image.mp t
    exact subset_union_left
  change Varies Z U M ∧ #M = #D-1
  refine ⟨⟨⟨?_,?_,?_,?_⟩,v⟩,by rw [l,card_erase_of_mem top]⟩
  · intro T t
    obtain ⟨Y,y,rfl⟩ := mem_image.mp t
    exact union_subset sdiff_subset ((h _ y).trans s)
  · intro x
    have z := sdiff_eq_empty_iff_subset.mp (subset_empty.mp (v ∅ x))
    exact w.not_ge (card_le_card z)
  · intro y
    obtain ⟨T,t,e⟩ := mem_image.mp y
    have b := on_block Z (h _ t)
    rw [e,inter_eq_right.mpr s] at b
    exact (mem_erase.mp t).1 b.symm
  intro P p Q q
  obtain ⟨R,r,rfl⟩ := mem_image.mp p
  obtain ⟨T,t,rfl⟩ := mem_image.mp q
  rw [show (Z \ U ∪ R) ∪ (Z \ U ∪ T) = Z \ U ∪ (R ∪ T) by
    rw [union_union_union_comm,union_self]]
  by_cases g : R ∪ T = U
  · rw [g,sdiff_union_of_subset s]
    exact .inl rfl
  have j := c _ (mem_of_mem_erase r) _ (mem_of_mem_erase t)
  exact .inr (mem_image.mpr ⟨_,mem_erase.mpr ⟨g,j⟩,rfl⟩)

theorem make_group (s : U ⊆ Z) (w : #U < #Z) {n : ℕ} (d : n+1 ≤ 2^#U) :
    ∃ A, Varies Z U A ∧ #A = n := by
  obtain ⟨D,f,a,u⟩ := increasing_count U d
  obtain ⟨X,x⟩ := card_pos.mp (show 0 < #D by omega)
  have top := upward a x (mem_powerset.mp (f x)) Subset.rfl
  have c : Joined D := fun _ y _ z => upward a y subset_union_left
    (union_subset (mem_powerset.mp (f y)) (mem_powerset.mp (f z)))
  obtain ⟨v,h⟩ := encode_valid s w f c top
  exact ⟨_,v,by rw [h,u,Nat.add_sub_cancel]⟩

end Frankl.TwoTriples
