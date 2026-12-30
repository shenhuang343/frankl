module

public import Frankl.NearCharge

/-!
# Summing the remainders outside the prescribed internal rows
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

structure Problem (e : Fin 4 ↪ α) (H : CubeFamily α) (k : ℕ) (Z : Finset α) : Prop where
  closed : Joined H
  base : part e H ∅ = core
  limit : Deficit e H k
  whole : part e H Z = cube

def subtotal (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) (f : Cells → ℤ) :=
  ∑ X ∈ others e H Z, f (part e H X)

lemma Problem.split (r : Problem e H k Z) (f : Cells → ℤ) :
    amount e H f = subtotal e H Z f + f cube + f core := split_amount r.base r.whole f

lemma Problem.stable (r : Problem e H k Z) (X) : Stable core (part e H X) :=
  part_stable r.closed (exact_in r.base) X

lemma subtotal_slack (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :
    subtotal e H Z slack = subtotal e H Z total + subtotal e H Z countL + subtotal e H Z countR := by
  unfold subtotal slack
  simp_rw [sum_add_distrib]

lemma subtotal_extra (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :
    subtotal e H Z extra = subtotal e H Z centre + subtotal e H Z central -
      2*(subtotal e H Z countL + subtotal e H Z countR) := by
  unfold subtotal extra
  simp_rw [sum_sub_distrib,← mul_sum,sum_add_distrib]

lemma subtotal_error (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :
    subtotal e H Z error = subtotal e H Z skew -
      3*(subtotal e H Z countL - subtotal e H Z countR) := by
  unfold subtotal error
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib]

theorem Problem.budget (r : Problem e H k Z) : 0 ≤ subtotal e H Z slack ∧
    0 ≤ subtotal e H Z extra ∧
    24*subtotal e H Z slack + 8*subtotal e H Z extra ≤ subtotal e H Z cost := by
  have h (X) := remainders (r.stable X)
  unfold subtotal
  refine ⟨sum_nonneg (fun X _ => (h X).1),sum_nonneg (fun X _ => (h X).2.1),?_⟩
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun X _ => (h X).2.2

theorem Problem.restrict (r : Problem e H k Z) (v : subtotal e H Z slack = 0) :
    -3*subtotal e H Z extra ≤ subtotal e H Z error ∧
      subtotal e H Z error ≤ 3*subtotal e H Z extra := by
  have s (X) (x : X ∈ others e H Z) : slack (part e H X) = 0 := by
    have h := (remainders (r.stable X)).1
    have j : slack (part e H X) ≤ subtotal e H Z slack :=
      single_le_sum (f:=fun Y => slack (part e H Y))
        (fun Y _ => (remainders (r.stable Y)).1) x
    omega
  unfold subtotal
  rw [mul_sum,mul_sum]
  exact ⟨sum_le_sum (fun X x => (control_error (r.stable X) (s X x)).1),
    sum_le_sum (fun X x => (control_error (r.stable X) (s X x)).2)⟩


end Frankl.NearOverlap
