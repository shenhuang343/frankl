module

public import Frankl.DirectionCuts

/-!
# Directional balance and the contribution of a missing point
-/

@[expose] public section
namespace Frankl.SingleFace
open Finset LocalWeights StopEvents Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {E : α → CubeFamily α}

/-- Twice the number of occurrences minus the row count, for one column. -/
noncomputable def mark (i : α) (A : CubeFamily α) : ℝ :=
  ∑ X ∈ A, if i ∈ X then (1:ℝ) else -1

noncomputable def score (V : Finset α) (q : α → ℝ) (A : CubeFamily α) : ℝ :=
  ∑ i ∈ V, q i * mark i A

lemma mark_eq (i : α) (A : CubeFamily α) :
    mark i A = 2*(#(A.filter (i ∈ ·)):ℝ) - #A := by
  rw [mark]
  calc
    _ = ∑ X ∈ A, (2*(if i ∈ X then (1:ℝ) else 0)-1) := by
      apply sum_congr rfl
      intro X _
      by_cases e : i ∈ X <;> norm_num [e]
    _ = _ := by rw [sum_sub_distrib,← mul_sum,← sum_filter];simp

lemma dual_mark (h : H ⊆ V.powerset) (hi : i ∈ V) :
    mark i (dual V H) = -mark i H := by
  rw [mark,dual,sum_image (dual_inj h),mark,← sum_neg_distrib]
  exact sum_congr rfl fun X _ => by by_cases e : i ∈ X <;> simp [hi,e]

lemma cube_mark (hi : i ∈ V) : mark i V.powerset = 0 := by
  have g := high_face hi (fun _ => 1)
  rw [← sum_filter] at g
  simp only [sum_const,nsmul_eq_mul,mul_one] at g
  rw [mark_eq,← g,sub_self]

lemma edges (hi : i ∈ V) (a : A ⊆ V.powerset) (r : Rising V A) :
    ∑ X ∈ V.powerset, (enter A X i:ℝ) = mark i A := by
  let f := fun X => if X ∈ A then (1:ℝ) else 0
  calc
    _ = ∑ X ∈ V.powerset, (f (insert i X)-f X) := by
      refine sum_congr rfl fun X _ => ?_
      by_cases e : X ∈ A
      · simp [enter,f,e,r X e i hi]
      by_cases g : insert i X ∈ A <;> simp [enter,f,e,g]
    _ = _ := by
      rw [sum_sub_distrib,high_face hi,mark_eq]
      have e (g : Finset α → ℝ) :
          ∑ X ∈ V.powerset, (if X ∈ A then g X else 0) = ∑ X ∈ A, g X := by
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr a]
      have t : (∑ X ∈ V.powerset, if i ∈ X then f X else 0) =
          ∑ X ∈ A, if i ∈ X then (1:ℝ) else 0 := by
        rw [← e]
        apply sum_congr rfl
        intro X _
        by_cases d : i ∈ X <;> simp [d,f]
      rw [t,show (∑ X ∈ V.powerset, f X) = ∑ _X ∈ A, (1:ℝ) from e (fun _ => 1),
        ← sum_filter]
      simp

lemma cost_eq (a : A ⊆ V.powerset) (r : Rising V A) :
    cost V q A = score V q A :=
  sum_congr rfl fun i hi => congrArg (q i * ·) (edges hi a r)

theorem adjustment (m : Matches V A E) (h : A ⊆ V.powerset) (hi : i ∈ V) :
    (∑ y ∈ V.powerset, (w A y - w A (insert i y))) -
      2*(∑ y ∈ V.powerset, if y ∈ E i then w A y else 0) = -mark i A := by
  rw [sum_sub_distrib,high_face hi,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,
    by_class h _ (fun y u => by simp [absent u]),mark,← sum_neg_distrib]
  refine sum_congr rfl fun X x => ?_
  refine Eq.trans (b:=∑ y ∈ gens A X, (-(if i ∈ X then (1:ℝ) else -1))*w A y) ?_
    (by rw [← mul_sum,Classes.mass x,mul_one])
  refine sum_congr rfl fun y g => ?_
  simp only [m i hi X x y g]
  by_cases e : i ∈ y
  · simp [e,(mem_gens.mp g).1 e]
    ring
  by_cases z : i ∈ X <;> simp [e,z]
  ring

end Frankl.SingleFace
