module

public import Frankl.NearDemand

/-!
# The two wing counts balance through an interval of sixteen rows
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

lemma Problem.balance (r : Problem e H k Z)
    (a : subtotal e H Z countL + subtotal e H Z countR = 2*(k:ℤ)+2)
    (w : subtotal e H Z extra ≤ 1) :
    subtotal e H Z countL = (k:ℤ)+1 ∧ subtotal e H Z countR = (k:ℤ)+1 := by
  have p := r.budget.1
  have d := r.deficits.2
  have z := subtotal_slack e H Z
  have b := r.restrict (by omega)
  have f := r.even_tips (by omega)
  have v := subtotal_error e H Z
  omega

def negative (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :=
  (others e H Z).filter (fun Y => centre (part e H Y) < 0)

lemma mem_negative : X ∈ negative e H Z ↔ X ∈ others e H Z ∧ centre (part e H X) < 0 := mem_filter

lemma sum_central (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :
    subtotal e H Z central = #(negative e H Z) := by
  unfold subtotal central negative
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma sum_left (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :
    subtotal e H Z countL = #(group e H Z wingL) := by
  unfold subtotal countL group
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma sum_right (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :
    subtotal e H Z countR = #(group e H Z wingR) := by
  unfold subtotal countR group
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem Problem.lower (r : Problem e H k Z) :
    2*k+2 ≤ #(group e H Z wingL) + #(group e H Z wingR) ∧
    k+2+2*(#(group e H Z wingL) + #(group e H Z wingR)) ≤ #(negative e H Z) ∧
    5*k+6 ≤ #(negative e H Z) := by
  have b := r.budget.2.1
  have d := r.demands
  rw [sum_left,sum_right,sum_central] at d
  omega

theorem Problem.balanced (r : Problem e H k Z) (w : #(negative e H Z) ≤ 5*k+7) :
    #(group e H Z wingL) = k+1 ∧ #(group e H Z wingR) = k+1 := by
  have b := r.budget.2.1
  have d := r.demands
  rw [sum_central] at d
  have a := r.balance (by omega) (by omega)
  rw [sum_left,sum_right] at a
  omega

theorem Problem.near (r : Problem e H k Z) (n : #H < 98 + 55*k) :
    subtotal e H Z cost < 16 ∧ #(group e H Z wingL) = k+1 ∧ #(group e H Z wingR) = k+1 := by
  have a := r.upper
  have b := r.budget
  have d := r.deficits
  have s := subtotal_slack e H Z
  have v := r.amount_cost
  have g := TwoTriples.deficits r.limit
  have j := r.split total
  rw [all_rows.2.2.1,core_rows.2.2.1] at j
  have u := r.balance (by omega) (by omega)
  rw [sum_left,sum_right] at u
  omega


end Frankl.NearOverlap
