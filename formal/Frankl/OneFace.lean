module

public import Frankl.FaceTransfer

/-!
# Removing an increasing event in the complemented cube
-/

@[expose] public section
namespace Frankl.SingleFace
open Finset LocalWeights StopEvents Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ}

def model (V : Finset α) (A : CubeFamily α) : CubeFamily α := V.powerset \ dual V A

lemma fit : model V A ⊆ V.powerset := sdiff_subset

lemma part (_hi : i ∈ V) (a : A ⊆ (V.erase i).powerset) : A ⊆ V.powerset :=
  fun _ x => mem_powerset.mpr ((mem_powerset.mp (a x)).trans (erase_subset ..))

lemma mem_model (a : A ⊆ V.powerset) :
    X ∈ model V A ↔ X ⊆ V ∧ V \ X ∉ A := by
  rw [model,mem_sdiff,mem_powerset]
  refine and_congr_right fun u => not_congr ?_
  constructor
  · intro m
    obtain ⟨Y,y,rfl⟩ := mem_image.mp m
    rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (a y))]
  exact fun x => mem_image.mpr ⟨V \ X,x,Finset.sdiff_sdiff_eq_self u⟩

lemma upward (r : Rising S A) (x : X ∈ A) (u : X ⊆ Y) (y : Y ⊆ S) : Y ∈ A := by
  suffices h : ∀ Z ⊆ S, Z ∪ X ∈ A by simpa only [union_eq_left.mpr u] using h Y y
  intro Z z
  induction Z using Finset.induction_on with
  | empty => simpa using x
  | @insert i Z hi ih =>
    rw [insert_union]
    exact r _ (ih ((subset_insert ..).trans z)) _ (z (mem_insert_self ..))

lemma lower_face (hi : i ∈ V) (a : A ⊆ (V.erase i).powerset) :
    (V.erase i).powerset ⊆ model V A := by
  intro X x
  obtain ⟨e,d⟩ := subset_erase.mp (mem_powerset.mp x)
  refine (mem_model (part hi a)).mpr ⟨e,fun y => ?_⟩
  exact (subset_erase.mp (mem_powerset.mp (a y))).2 (mem_sdiff.mpr ⟨hi,d⟩)

lemma includes (hi : i ∈ V) (p : P ⊆ V.powerset) (u : A ⊆ avoid V P ∅ i) :
    P ⊆ model V A := by
  intro X x
  refine (mem_model (part hi (u.trans (filter_subset ..)))).mpr ⟨mem_powerset.mp (p x),fun y => ?_⟩
  obtain ⟨g,d⟩ := mem_filter.mp (u y)
  have f : i ∈ X := by
    by_contra v
    exact (subset_erase.mp (mem_powerset.mp g)).2 (mem_sdiff.mpr ⟨hi,v⟩)
  exact d ⟨X,mem_union_left _ x,f,sdiff_disjoint⟩

lemma model_joined (hi : i ∈ V) (a : A ⊆ (V.erase i).powerset) (r : Rising (V.erase i) A) :
    Joined (model V A) := by
  have g := part hi a
  intro X x Y y
  obtain ⟨v,o⟩ := (mem_model g).mp x
  obtain ⟨w,l⟩ := (mem_model g).mp y
  refine (mem_model g).mpr ⟨union_subset v w,fun t => ?_⟩
  have d : i ∈ X ∪ Y := by
    by_contra u
    exact (subset_erase.mp (mem_powerset.mp (a t))).2 (mem_sdiff.mpr ⟨hi,u⟩)
  rcases mem_union.mp d with m | m
  · exact o (upward r t (sdiff_subset_sdiff Subset.rfl subset_union_left)
      (subset_erase.mpr ⟨sdiff_subset,fun u => (mem_sdiff.mp u).2 m⟩))
  exact l (upward r t (sdiff_subset_sdiff Subset.rfl subset_union_right)
    (subset_erase.mpr ⟨sdiff_subset,fun u => (mem_sdiff.mp u).2 m⟩))

lemma model_mark (a : A ⊆ V.powerset) (hi : i ∈ V) :
    mark i (model V A) = mark i A := by
  have h := sum_sdiff (dual_cube V A) (f:=fun X => if i ∈ X then (1:ℝ) else -1)
  change mark i (model V A) + mark i (dual V A) = mark i V.powerset at h
  rw [cube_mark hi,dual_mark a hi] at h
  linarith only [h]

theorem model_score (hi : i ∈ V) (a : A ⊆ (V.erase i).powerset) (r : Rising (V.erase i) A) :
    score V q (model V A) = cost (V.erase i) q A - q i * #A := by
  have h : mark i A = -(#A:ℝ) := by
    have z (Y : Finset α) (y : Y ∈ A) := (subset_erase.mp (mem_powerset.mp (a y))).2
    rw [mark,sum_congr (rfl : A = A) (fun Y y => ite_eq_right (z Y y) :
      ∀ Y ∈ A, (if i ∈ Y then (1:ℝ) else -1) = -1)]
    simp
  rw [score,sum_congr (rfl : V = V) (fun j hj =>
    congrArg (q j * ·) (model_mark (part hi a) hj)),← add_sum_erase _ _ hi,h,cost_eq a r,score]
  ring


/-- Test only union-closed extensions in the cube with one full lower face. -/
def LowerTest (V : Finset α) (P : CubeFamily α) (q : α → ℝ) : Prop :=
  ∀ H ⊆ V.powerset, Joined H → P ⊆ H →
    (∃ i ∈ V, (V.erase i).powerset ⊆ H) → 0 ≤ score V q H

theorem necessary (p : P ⊆ V.powerset) (h : LowerTest V P q) : FaceTest V P q := by
  intro i hi A d r
  have a : A ⊆ (V.erase i).powerset := d.trans (filter_subset ..)
  have t := h _ fit (model_joined hi a r) (includes hi p d) ⟨i,hi,lower_face hi a⟩
  rwa [model_score hi a r,sub_nonneg] at t

theorem cycle (p : P ⊆ V.powerset) (w : ∀ i ∈ V, 0 ≤ q i) :
    StableTest V P q ↔ FaceTest V P q := by
  refine ⟨fun t => necessary p ?_,sufficient w⟩
  intro H h c s _
  exact t H h ⟨c,fun X x Y y => c _ x _ (s y)⟩

theorem reduction (p : P ⊆ V.powerset) (w : ∀ i ∈ V, 0 ≤ q i) :
    StableTest V P q ↔ LowerTest V P q := by
  rw [cycle p w]
  refine ⟨fun t H h c s _ => sufficient w t H h ?_,necessary p⟩
  exact ⟨c,fun X x Y y => c _ x _ (s y)⟩

end Frankl.SingleFace
