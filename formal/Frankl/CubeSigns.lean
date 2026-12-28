module

public import Frankl.Vaughan
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The Euclidean norm of an arbitrary balance vector
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def linearCube (V : Finset α) (w : α → ℝ) (X : Finset α) :=
  ∑ i ∈ V, w i * (if i ∈ X then (1:ℝ) else -1)

lemma cube_insert (hi : i ∉ V) (x : X ∈ V.powerset) (w : α → ℝ) :
    linearCube (insert i V) w X = linearCube V w X - w i ∧
    linearCube (insert i V) w (insert i X) = linearCube V w X + w i := by
  have a : i ∉ X := fun y => hi (mem_powerset.mp x y)
  have e : linearCube V w (insert i X) = linearCube V w X := by
    refine sum_congr rfl fun j hj => ?_
    have z : j ≠ i := fun f => hi (f ▸ hj)
    simp [z]
  unfold linearCube at *
  rw [sum_insert hi,sum_insert hi,e]
  simp [a,sub_eq_add_neg,add_comm]

lemma cube_square (V : Finset α) (w : α → ℝ) :
    (∑ X ∈ V.powerset, (linearCube V w X)^2) = (2:ℝ)^#V * ∑ i ∈ V, (w i)^2 := by
  induction V using Finset.induction_on with
  | empty => simp [linearCube]
  | @insert i V o ih =>
    rw [sum_powerset_insert o,← sum_add_distrib]
    calc
      _ = ∑ X ∈ V.powerset, (2*(linearCube V w X)^2+2*(w i)^2) := by
        refine sum_congr rfl fun X x => ?_
        obtain ⟨e,f⟩ := cube_insert o x w
        rw [e,f]
        ring
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,ih,sum_const,nsmul_eq_mul,card_powerset,
          card_insert_of_notMem o,sum_insert o,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
        ring

noncomputable def sign (H : CubeFamily α) (X : Finset α) := if X ∈ H then (1:ℝ) else -1

lemma total_linear (V : Finset α) (w : α → ℝ) (H : CubeFamily α) :
    ∑ X ∈ H, linearCube V w X = score V w H := by
  unfold linearCube score mark
  rw [sum_comm]
  simp only [mul_sum]

lemma correlation (h : H ⊆ V.powerset) (w : α → ℝ) :
    ∑ X ∈ V.powerset, sign H X * linearCube V w X = 2*score V w H := by
  have s (X : Finset α) : sign H X * linearCube V w X =
      2*(if X ∈ H then linearCube V w X else 0)-linearCube V w X := by
    by_cases a : X ∈ H <;> simp [sign,a]
    ring
  simp only [s,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr h,total_linear,cube_score,sub_zero]


theorem balance_square (h : H ⊆ V.powerset) (v : V.Nonempty) :
    (∑ i ∈ V, (mark i H)^2) ≤ ((2:ℝ)^(#V-1))^2 := by
  let w := fun i => mark i H
  let K := (2:ℝ)^(#V-1)
  have b : (2:ℝ)^#V = 2*K := by
    unfold K
    rw [mul_comm,← pow_succ,Nat.sub_add_cancel (card_pos.mpr v)]
  have g : 0 ≤ ∑ X ∈ V.powerset,
      (linearCube V w X ^ 2 - 2*K*(sign H X * linearCube V w X) + K^2) := by
    apply sum_nonneg
    intro X _
    by_cases a : X ∈ H
    · rw [sign,ite_eq_left a]
      linarith only [sq_nonneg (linearCube V w X-K)]
    rw [sign,ite_eq_right a]
    linarith only [sq_nonneg (linearCube V w X+K)]
  have a : score V w H = ∑ i ∈ V, w i^2 :=
    sum_congr rfl fun i _ => (pow_two (w i)).symm
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,cube_square,correlation h,
    a,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,b] at g
  change (∑ i ∈ V, w i^2) ≤ K^2
  apply le_of_mul_le_mul_left _ (show 0 < K by unfold K;positivity)
  linarith only [g]

end Frankl.SmallExtension
