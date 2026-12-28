module

public import Frankl.OneFace

/-!
# Equivalent tests with no restriction on the outside rows
-/

@[expose] public section
namespace Frankl.SingleFace
open Finset LocalWeights StopEvents Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {q : α → ℝ}

lemma trace_sum (F : Finset (Finset α)) (S : Finset α) (g : Finset α → ℝ) :
    ∑ Z ∈ F.image (fun x => x \ S), ∑ X ∈ fibre F S Z, g X =
      ∑ x ∈ F, g (x ∩ S) := by
  have split := sum_fiberwise_of_maps_to
    (s := F) (t := F.image fun x => x \ S) (g := fun x => x \ S)
    (fun x hx => mem_image_of_mem _ hx) (fun x => g (x ∩ S))
  refine Eq.trans ?_ split
  apply sum_congr rfl
  intro Z _
  unfold fibre
  refine sum_image ?_
  intro x hx y hy eq
  change x ∩ S = y ∩ S at eq
  have a := (mem_filter.mp hx).2
  have b := (mem_filter.mp hy).2
  calc
    x = x \ S ∪ x ∩ S := (sdiff_union_inter x S).symm
    _ = y \ S ∪ y ∩ S := by rw [a, b, eq]
    _ = y := sdiff_union_inter y S

/-- All union-closed families containing the prescribed rows, including
families with rows using elements outside the test ground. -/
def Extensions (V : Finset α) (P : CubeFamily α) (q : α → ℝ) : Prop :=
  ∀ F, Joined F → P ⊆ F → 0 ≤ score V q F

lemma distribute (F : CubeFamily α) (V : Finset α) (q : α → ℝ) :
    score V q F = ∑ Z ∈ F.image (fun x => x \ V), score V q (fibre F V Z) := by
  unfold score
  rw [sum_comm (s:=F.image (fun x => x \ V))]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum,mark]
  unfold mark
  rw [trace_sum]
  simp only [mem_inter,hi,and_true]

theorem stable_extends (p : P ⊆ V.powerset) (f : StableTest V P q) :
    Extensions V P q := by
  intro F c s
  rw [distribute]
  exact sum_nonneg fun _ _ => f _ fibre_internal (fibre_stable c s p)

theorem all_extensions (p : P ⊆ V.powerset) (w : ∀ i ∈ V, 0 ≤ q i) :
    Extensions V P q ↔ LowerTest V P q := by
  exact ⟨fun f H _ c s _ => f H c s,fun h => stable_extends p ((reduction p w).mpr h)⟩

theorem extension_faces (p : P ⊆ V.powerset) (w : ∀ i ∈ V, 0 ≤ q i) :
    Extensions V P q ↔ FaceTest V P q :=
  (all_extensions p w).trans ((reduction p w).symm.trans (cycle p w))

theorem abundant (p : P ⊆ V.powerset) (w : ∀ i ∈ V, 0 ≤ q i) (pos : 0 < ∑ i ∈ V, q i)
    (f : FaceTest V P q) (c : Joined H) (s : P ⊆ H) :
    ∃ i ∈ V, #H ≤ 2*#(H.filter (i ∈ ·)) := by
  by_contra! d
  have t := (extension_faces p w).mpr f _ c s
  have neg : ∀ i ∈ V, mark i H ≤ -1 := by
    intro i hi
    rw [mark_eq]
    have b : 2*(#(H.filter (i ∈ ·)):ℝ)+1 ≤ #H := by
      exact_mod_cast (show 2*#(H.filter (i ∈ ·))+1 ≤ #H from d i hi)
    linarith only [b]
  have e := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (neg i hi) (w i hi))
  rw [← sum_mul] at e
  unfold score at t
  linarith only [t,e,pos]

end Frankl.SingleFace
