module

public import Frankl.OverlapEquality

/-!
# Counting the three repeating kinds of sections
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

def group (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) (B : Cells) :=
  (others e H Z).filter (fun X => part e H X = B)

lemma mem_group : X ∈ group e H Z B ↔ X ∈ others e H Z ∧ part e H X = B := mem_filter

structure Pattern (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) : Prop where
  base : part e H ∅ = core
  full : part e H Z = cube
  shape : ∀ X ∈ others e H Z, choices (part e H X)

lemma Extremal.pattern (r : Extremal e H k) (p : part e H Z = cube) : Pattern e H Z :=
  ⟨r.base,p,fun _ => r.shape p⟩

lemma group_sum (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) (B : Cells) (v : ℤ) :
    (∑ X ∈ others e H Z, if part e H X = B then v else 0) = (#(group e H Z B):ℤ)*v := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma Pattern.split (r : Pattern e H Z) (f : Cells → ℤ) :
    amount e H f = (#(group e H Z middle):ℤ)*f middle +
      (#(group e H Z wingL):ℤ)*f wingL + (#(group e H Z wingR):ℤ)*f wingR + f cube + f core := by
  rw [split_amount r.base r.full,← group_sum,← group_sum,← group_sum,← sum_add_distrib,
    ← sum_add_distrib]
  congr 2
  refine sum_congr rfl fun X x => ?_
  have a : middle ≠ wingL := by decide
  have b : middle ≠ wingR := by decide
  have c : wingL ≠ wingR := by decide
  rcases r.shape X x with w|w|w <;> simp only [w,ite_true,ite_eq_right a,ite_eq_right b,ite_eq_right c,
    ite_eq_right a.symm,ite_eq_right b.symm,ite_eq_right c.symm,add_zero,zero_add]

lemma Pattern.central (r : Pattern e H Z) :
    amount e H centre = 2 + 2*((#(group e H Z wingL):ℤ) + #(group e H Z wingR)) -
      #(group e H Z middle) := by
  rw [r.split,centre_rows.2.1,wing_rows.2.2.1,wing_rows.2.2.2.1,
    all_rows.2.1,core_rows.2.1]
  omega

lemma Pattern.tips (r : Pattern e H Z) :
    amount e H total = 2 - ((#(group e H Z wingL):ℤ) + #(group e H Z wingR)) := by
  rw [r.split,centre_rows.2.2.1,wing_rows.2.2.2.2.1,wing_rows.2.2.2.2.2.1,
    all_rows.2.2.1,core_rows.2.2.1]
  omega


end Frankl.TwoTriples
