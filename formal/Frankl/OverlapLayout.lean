module

public import Frankl.OverlapBits

/-!
# The external data describing equality cases
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α}

structure Valid (Z : Finset α) (A : CubeFamily α) : Prop where
  fit : ∀ X ∈ A, X ⊆ Z
  lower : ∅ ∉ A
  upper : Z ∉ A
  joins : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y = Z ∨ X ∪ Y ∈ A

def Meet (Z : Finset α) (A C : CubeFamily α) :=
  ∀ X ∈ A, ∀ Y ∈ C, X ∪ Y = Z

lemma Meet.symm (h : Meet Z A C) : Meet Z C A :=
  fun X x Y y => (union_comm X Y).trans (h Y y X x)

def runs (k : ℕ) (B : Cells) := if B = middle then 5*k+6 else k+1

structure Layout (Z : Finset α) (g : Cells → CubeFamily α) (k : ℕ) : Prop where
  ne : Z ≠ ∅
  valid : ∀ B, choices B → Valid Z (g B)
  meet : ∀ B L, choices B → choices L → B ≠ L → Meet Z (g B) (g L)
  count : ∀ B, choices B → #(g B) = runs k B

theorem Extremal.layout (r : Extremal e H k) (p : part e H Z = cube) :
    Layout Z (group e H Z) k := by
  have d := r.pattern p
  have n := r.count p
  refine ⟨cube_nonempty r.base p,?_,?_,?_⟩
  · intro B _
    exact ⟨fun _ x => r.below p x,fun x => (group_live x).2.1 rfl,
      fun x => (group_live x).1 rfl,fun _ x _ y => d.within r.closed x y⟩
  · exact fun _ _ _ _ w _ x _ y => d.cross r.closed x y w
  intro B b
  rcases b with rfl|rfl|rfl
  · simpa [runs] using n.many
  · simpa [runs,show wingL ≠ middle by decide] using n.lefts
  simpa [runs,show wingR ≠ middle by decide] using n.rights

def kinds : Finset Cells := {middle,wingL,wingR}

lemma mem_kinds : B ∈ kinds ↔ choices B := by
  simp only [kinds,mem_insert,mem_singleton,choices]

def blocks (Z : Finset α) (g : Cells → CubeFamily α) :=
  insert (∅,core) (insert (Z,cube) (kinds.biUnion (fun B => (g B).image (fun X => (X,B)))))

lemma mem_blocks : (X,B) ∈ blocks Z g ↔
    X = ∅ ∧ B = core ∨ X = Z ∧ B = cube ∨ choices B ∧ X ∈ g B := by
  simp only [blocks,mem_insert,Prod.mk.injEq,mem_biUnion,mem_image,mem_kinds]
  simp

lemma base_block (Z : Finset α) (g : Cells → CubeFamily α) : (∅,core) ∈ blocks Z g :=
  mem_insert_self ..

lemma top_block (Z : Finset α) (g : Cells → CubeFamily α) : (Z,cube) ∈ blocks Z g :=
  mem_insert_of_mem (mem_insert_self ..)

lemma regular_block (Z : Finset α) (b : choices B) (x : X ∈ g B) : (X,B) ∈ blocks Z g :=
  mem_blocks.mpr (.inr (.inr ⟨b,x⟩))


end Frankl.TwoTriples
