module

public import Frankl.NearTotals

/-!
# The compulsory numbers of negative sections
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

lemma skew_sum (e : Fin 4 ↪ α) (H : CubeFamily α) :
    2 * amount e H skew = bias H (e 2) - bias H (e 3) := by
  unfold amount
  simp_rw [mul_sum,← bias_diff,sum_sub_distrib,bias_sum]

lemma Problem.deficits (r : Problem e H k Z) :
    subtotal e H Z centre ≤ -(k:ℤ)-2 ∧ subtotal e H Z total ≤ -2*(k:ℤ)-2 := by
  obtain ⟨a,b⟩ := TwoTriples.deficits r.limit
  rw [r.split,all_rows.2.1,core_rows.2.1] at a
  rw [r.split,all_rows.2.2.1,core_rows.2.2.1] at b
  omega

lemma Problem.demands (r : Problem e H k Z) :
    2*(k:ℤ)+2 ≤ subtotal e H Z countL + subtotal e H Z countR ∧
    (k:ℤ) + 2 + 2*(subtotal e H Z countL + subtotal e H Z countR) + subtotal e H Z extra ≤
      subtotal e H Z central ∧
    5*(k:ℤ)+6 ≤ subtotal e H Z central := by
  obtain ⟨a,b⟩ := r.deficits
  obtain ⟨d,f,_⟩ := r.budget
  have g := subtotal_slack e H Z
  have w := subtotal_extra e H Z
  omega

lemma Problem.amount_cost (r : Problem e H k Z) :
    subtotal e H Z cost + 82 = (#H:ℤ) + 7*amount e H centre + 24*amount e H total := by
  have a := cost_sum e H
  rw [r.split cost,all_rows.2.2.2,core_rows.2.2.2] at a
  omega

lemma Problem.upper (r : Problem e H k Z) :
    subtotal e H Z cost + 82 + 55*(k:ℤ) ≤ (#H:ℤ) := by
  obtain ⟨a,b⟩ := TwoTriples.deficits r.limit
  have y := r.amount_cost
  omega

lemma Problem.paid (r : Problem e H k Z) (x : X ∈ others e H Z) :
    cost (part e H X) ≤ subtotal e H Z cost :=
  single_le_sum (f:=fun Y => cost (part e H Y))
    (fun Y _ => (cost_classification (r.stable Y)).1) x

lemma Problem.even_tips (r : Problem e H k Z)
    (v : subtotal e H Z total = -2*(k:ℤ)-2) : subtotal e H Z skew = 0 := by
  have y := total_sum e H
  rw [r.split total,all_rows.2.2.1,core_rows.2.2.1] at y
  have w := skew_sum e H
  rw [r.split skew,show skew core = 0 by decide,show skew cube = 0 by decide] at w
  have a := r.limit 0
  have b := r.limit 1
  have c := r.limit 2
  have d := r.limit 3
  omega


end Frankl.NearOverlap
