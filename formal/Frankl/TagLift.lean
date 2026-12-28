module

public import Frankl.FaceAlternative
public import Frankl.FreeDirection

/-!
# Adding one tested slice without changing the old internal rows
-/

@[expose] public section
namespace Frankl.SingleFace
open Finset LocalWeights StopEvents Classes EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def padded (V S : Finset α) (B : CubeFamily α) :=
  (S.powerset \ V.powerset) ∪ B

lemma padded_fit (d : V ⊆ S) (b : B ⊆ V.powerset) :
    padded V S B ⊆ S.powerset :=
  union_subset sdiff_subset (fun _ x => mem_powerset.mpr ((mem_powerset.mp (b x)).trans d))

lemma padded_inside (x : X ∈ padded V S B) (u : X ⊆ V) : X ∈ B :=
  (mem_union.mp x).resolve_left (fun h => (mem_sdiff.mp h).2 (mem_powerset.mpr u))

lemma padded_pair (c : Joined B) (x : X ⊆ S) (y : Y ⊆ S)
    (u : X ⊆ V → X ∈ B) (v : Y ⊆ V → Y ∈ B) : X ∪ Y ∈ padded V S B := by
  by_cases h : X ∪ Y ⊆ V
  · exact mem_union_right _ (c _ (u (subset_union_left.trans h)) _ (v (subset_union_right.trans h)))
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_powerset.mpr (union_subset x y),
    fun z => h (mem_powerset.mp z)⟩)

lemma padded_stable (d : V ⊆ S) (b : B ⊆ V.powerset) (c : Joined B)
    (a : A ⊆ S.powerset) (t : A ∩ V.powerset ⊆ B) : Stable A (padded V S B) := by
  have e := padded_fit d b
  refine ⟨fun X x Y y => padded_pair c (mem_powerset.mp (e x)) (mem_powerset.mp (e y))
    (padded_inside x) (padded_inside y),fun X x Y y => ?_⟩
  exact padded_pair c (mem_powerset.mp (e x)) (mem_powerset.mp (a y))
    (padded_inside x) (fun u => t (mem_inter.mpr ⟨y,mem_powerset.mpr u⟩))

lemma padded_mark (d : V ⊆ S) (b : B ⊆ V.powerset) (hi : i ∈ V) :
    mark i (padded V S B) = mark i B := by
  have z : Disjoint (S.powerset \ V.powerset) B :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (b v)
  have s : V.powerset ⊆ S.powerset := fun _ u => mem_powerset.mpr ((mem_powerset.mp u).trans d)
  have f := sum_sdiff s (f:=fun X => if i ∈ X then (1:ℝ) else -1)
  change mark i (S.powerset \ V.powerset) + mark i V.powerset = mark i S.powerset at f
  rw [cube_mark hi,cube_mark (d hi),add_zero] at f
  rw [mark,padded,sum_union z]
  exact (congrArg (· + mark i B) f).trans (zero_add _)

lemma stack_mark (hj : j ∉ S) (a : A ⊆ S.powerset) (b : B ⊆ S.powerset) (hi : i ∈ S) :
    mark i (stack j A B) = mark i A + mark i B := by
  rw [mark,stack,sum_union (independent hj a B),sum_image (lift_inj hj b),mark,mark]
  have d : i ≠ j := fun e => hj (e ▸ hi)
  simp only [mem_insert,d,false_or]

lemma internal_stack (hj : j ∉ V) :
    stack j A B ∩ V.powerset = A ∩ V.powerset := by
  ext X
  refine ⟨fun x => ?_,fun x => mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp x).1,(mem_inter.mp x).2⟩⟩
  obtain ⟨e,f⟩ := mem_inter.mp x
  refine mem_inter.mpr ⟨(mem_union.mp e).resolve_right ?_,f⟩
  intro y
  obtain ⟨Y,_,rfl⟩ := mem_image.mp y
  exact hj (mem_powerset.mp f (mem_insert_self ..))

theorem tag [Infinite α] (c : Joined A) (b : B ⊆ V.powerset) (k : Joined B)
    (t : A ∩ V.powerset ⊆ B) : ∃ H : CubeFamily α, Joined H ∧
      H ∩ V.powerset = A ∩ V.powerset ∧ ∀ i ∈ V, mark i H = mark i A + mark i B := by
  let S := V ∪ A.biUnion id
  obtain ⟨j,hj⟩ := S.exists_notMem
  have d : V ⊆ S := subset_union_left
  have a : A ⊆ S.powerset := fun X x => mem_powerset.mpr fun _ u =>
    mem_union_right _ (mem_biUnion.mpr ⟨X,x,u⟩)
  refine ⟨_,FullRows.joined j c (padded_stable d b k a t),internal_stack (fun u => hj (d u)),?_⟩
  intro i hi
  rw [stack_mark hj a (padded_fit d b) (d hi),padded_mark d b hi]

end Frankl.SingleFace
