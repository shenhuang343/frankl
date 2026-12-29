module

public import Frankl.ResidualDensity

/-!
# The additive structure of stable test biases
-/

@[expose] public section
namespace Frankl.SignedFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces AtomFC Restricted SmallExtension EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def bias (B : CubeFamily α) (i : α) : ℤ := 2*(#(B.filter (i ∈ ·)):ℤ) - #B

lemma to_mark (B : CubeFamily α) (i : α) : (bias B i:ℝ) = mark i B := by
  rw [mark_eq,bias]
  push_cast
  rfl

/-- An increment that works for every extension with this exact internal family. -/
def Adds (V : Finset α) (P : CubeFamily α) (z : α → ℤ) :=
  ∀ H, Joined H → H ∩ V.powerset = P →
    ∃ F, Joined F ∧ F ∩ V.powerset = P ∧ ∀ i ∈ V, bias F i = bias H i + z i

variable {z y : α → ℤ}

lemma Adds.zero (V : Finset α) (P : CubeFamily α) : Adds V P (fun _ => 0) :=
  fun H c h => ⟨H,c,h,by simp⟩

lemma Adds.congr (a : Adds V P z) (e : ∀ i ∈ V, z i = y i) : Adds V P y := by
  intro H c h
  obtain ⟨F,f,r,t⟩ := a H c h
  exact ⟨F,f,r,fun i hi => (t i hi).trans (congrArg (bias H i + ·) (e i hi))⟩

lemma Adds.add (a : Adds V P z) (b : Adds V P y) : Adds V P (fun i => z i + y i) := by
  intro H c h
  obtain ⟨F,f,r,t⟩ := a H c h
  obtain ⟨G,g,s,u⟩ := b F f r
  exact ⟨G,g,s,fun i hi => by rw [u i hi,t i hi,add_assoc]⟩

lemma Adds.mul (a : Adds V P z) (m : ℕ) : Adds V P (fun i => (m:ℤ)*z i) := by
  induction m with
  | zero => simpa using Adds.zero V P
  | succ m ih => exact (ih.add a).congr fun _ _ => by simp [add_mul]

lemma Adds.sum {β : Type*} (J : Finset β) {w : β → α → ℤ}
    (a : ∀ j ∈ J, Adds V P (w j)) : Adds V P (fun i => ∑ j ∈ J, w j i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using Adds.zero V P
  | @insert j J h ih =>
    exact ((a _ (mem_insert_self ..)).add
      (ih (fun k hk => a k (mem_insert_of_mem hk)))).congr fun _ _ => by rw [sum_insert h]

lemma pad_for_test (d : V ⊆ S) (b : B ⊆ V.powerset) (k : Stable P B)
    (a : A ⊆ S.powerset) (t : A ∩ V.powerset = P) : Stable A (padded V S B) := by
  have e := padded_fit d b
  refine ⟨fun X x Y y => padded_pair k.1 (mem_powerset.mp (e x)) (mem_powerset.mp (e y))
    (padded_inside x) (padded_inside y),fun X x Y y => ?_⟩
  by_cases h : X ∪ Y ⊆ V
  · refine mem_union_right _ (k.2 _ (padded_inside x (subset_union_left.trans h)) _ ?_)
    rw [← t]
    exact mem_inter.mpr ⟨y,mem_powerset.mpr (subset_union_right.trans h)⟩
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_powerset.mpr
    (union_subset (mem_powerset.mp (e x)) (mem_powerset.mp (a y))),fun u => h (mem_powerset.mp u)⟩)

theorem test [Infinite α] (b : B ⊆ V.powerset) (k : Stable P B) : Adds V P (bias B) := by
  intro A c t
  let S := V ∪ A.biUnion id
  obtain ⟨j,hj⟩ := S.exists_notMem
  have d : V ⊆ S := subset_union_left
  have a : A ⊆ S.powerset := fun X x => mem_powerset.mpr fun _ u =>
    mem_union_right _ (mem_biUnion.mpr ⟨X,x,u⟩)
  refine ⟨_,FullRows.joined j c (pad_for_test d b k a t),
    (internal_stack (fun u => hj (d u))).trans t,fun i hi => ?_⟩
  have h := stack_mark hj a (padded_fit d b) (d hi)
  rw [padded_mark d b hi,← to_mark,← to_mark,← to_mark] at h
  exact_mod_cast h

lemma bias_fibres (H : CubeFamily α) (u : i ∈ V) :
    ∑ Z ∈ H.image (fun x => x \ V), bias (fibre H V Z) i = bias H i := by
  suffices (↑(∑ Z ∈ H.image (fun x => x \ V), bias (fibre H V Z) i):ℝ) = ↑(bias H i) by
    exact_mod_cast this
  rw [Int.cast_sum,to_mark]
  simp_rw [to_mark,mark]
  rw [trace_sum]
  simp only [mem_inter,u,and_true]

theorem from_extension [Infinite α] (p : P ⊆ V.powerset) (a : P ⊆ H)
    (c : Joined H) : Adds V P (bias H) := by
  refine (Adds.sum (w:=fun Z => bias (fibre H V Z)) (H.image (fun x => x \ V))
    (fun _ _ => test fibre_internal (fibre_stable c a p))).congr (fun i hi => ?_)
  exact bias_fibres H hi


end Frankl.SignedFC
