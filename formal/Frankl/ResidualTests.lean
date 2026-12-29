module

public import Frankl.LayerBalance
public import Frankl.TestMatrix

/-!
# Strict tests on the residual columns lifted to the whole marked cube
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T R : α → CubeFamily α} {a : α → ℕ}

lemma unit_decrease (p : P ⊆ W.powerset) (f : ¬ Certificate W P) :
    ∃ (T : α → CubeFamily α) (a : α → ℕ), (∀ i ∈ W, Simple W P i (T i)) ∧
      (∀ i ∈ W, a i ≤ 2^((#W-1)^2)) ∧
      ∀ j ∈ W, (∑ i ∈ W, (a i:ℝ) * mark j (T i)) ≤ -1 := by
  rcases W.eq_empty_or_nonempty with u|u
  · exact ⟨fun _ => ∅,fun _ => 0,by simp [u]⟩
  obtain ⟨q,v,d,b,h⟩ := alternative p u f
  choose! T t z using h
  have g : ({W} : CubeFamily α) ⊆ W.powerset :=
    singleton_subset_iff.mpr (mem_powerset.mpr Subset.rfl)
  obtain ⟨a,w,r⟩ := solve_tests u (losses_strict v b t z) t g
  refine ⟨T,a,t,w,fun j hj => ?_⟩
  have m : mark j {W} = 1 := by simp [mark,hj]
  linarith only [r j hj,m]

lemma parts (p : P ⊆ V.powerset) : leftOver V P ∪ covered P = V :=
  sdiff_union_of_subset (covered_sub p)

lemma apart (V : Finset α) (P : CubeFamily α) :
    Disjoint (leftOver V P) (covered P) := disjoint_sdiff.symm

lemma test_lift (p : P ⊆ V.powerset) (d : Deletable P) (u : leftOver V P = W)
    (t : Simple W (P ∩ W.powerset) i B) :
    box B (covered P).powerset ⊆ V.powerset ∧ Joined (box B (covered P).powerset) ∧
      P ⊆ box B (covered P).powerset := by
  subst W
  refine ⟨?_,box_closed t.closed (fun _ x _ y =>
    mem_powerset.mpr (union_subset (mem_powerset.mp x) (mem_powerset.mp y))),?_⟩
  · have b := box_fit t.fit (Subset.rfl : (covered P).powerset ⊆ (covered P).powerset)
    rwa [parts p] at b
  intro Y y
  have a := t.includes (mem_inter.mpr ⟨d.project y,
    mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (p y)) Subset.rfl)⟩)
  simpa only [sdiff_union_inter] using box_intro a
    (mem_powerset.mpr (inter_subset_right (s₁:=Y) (s₂:=covered P)))

lemma test_zero (u : leftOver V P = W) (b : B ⊆ W.powerset) (h : j ∈ covered P) :
    mark j (box B (covered P).powerset) = 0 := by
  subst W
  rw [box_symm,box_mark (apart V P).symm Subset.rfl b h,cube_mark h,mul_zero]

lemma test_fall (u : leftOver V P = W)
    (b : ∀ i ∈ W, T i ⊆ W.powerset) (hj : j ∈ W)
    (h : (∑ i ∈ W, (a i:ℝ)*mark j (T i)) ≤ -1) :
    (∑ i ∈ W, ((repetitions V P * a i:ℕ):ℝ)*mark j (box (T i) (covered P).powerset)) ≤
      -(repetitions V P:ℝ) * 2^#(covered P) := by
  subst W
  have d : (0:ℝ) ≤ repetitions V P * (2:ℝ)^#(covered P) := by positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h d).trans_eq (by ring))
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [box_mark (apart V P) (b i hi) Subset.rfl hj,card_powerset]
  push_cast
  ring

end Frankl.AtomFC
