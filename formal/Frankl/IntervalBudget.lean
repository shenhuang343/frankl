module

public import Frankl.IntervalLoss

/-!
# Two integer bounds and the charge for a short rising interval
-/

@[expose] public section
namespace Frankl.AverageGap
open Finset LocalWeights UnionImage

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {f : Finset α → Finset α}

lemma doubled (n k : ℕ) : (2*(k+1)+(if k < n then 1 else 0))*2^n ≤
    2*n*2^n + 2*2^k := by
  by_cases u : k < n
  · rw [ite_eq_left u]
    by_cases v : n = k+1
    · rw [v,pow_succ]
      nlinarith
    have t : 2*(k+1)+1 ≤ 2*n := by omega
    exact (Nat.mul_le_mul_right _ t).trans (Nat.le_add_right ..)
  rw [ite_eq_right u,Nat.add_zero]
  nlinarith only [supporting_line n k]

lemma charge_short (a : Representation P V V f) (s : S ⊆ V) (x : X ∈ P) :
    (2*(#S+1) + (if #(f X \ X) < #(V \ S) then 1 else 0)) * 2^#V ≤
      2 * #X * 2^#V + 2 * #(V \ f X) * 2^#V + 2 * 2^#S * 2^#(f X \ X) := by
  have v : #X + #(f X \ X) + #(V \ f X) = #V := by
    rw [Nat.add_comm #X,card_sdiff_add_card_eq_card (a.inc _ x),
      Nat.add_comm,card_sdiff_add_card_eq_card (a.under x)]
  have t := doubled #V (#S + #(f X \ X))
  have w := card_sdiff_add_card_eq_card s
  simp only [pow_add,show (#S + #(f X \ X) < #V) = (#(f X \ X) < #(V \ S)) by
    apply propext; omega] at t
  nlinarith only [t,congrArg (· * 2^#V) v]

theorem allotted (a : Representation P V V f) :
    (∑ X ∈ P, 2^#(f X \ X)) ≤ 2^#V := by
  rw [← card_powerset]
  exact a.intervals.trans (card_le_card (filter_subset _ _))

lemma reserve (a : Representation P V V f) (s : S ⊆ V) :
    #P * (2*(#S+1)) + #(shortRows P f #(V \ S)) ≤
      2*(∑ X ∈ P, #X) + 2*(∑ X ∈ P, #(V \ f X)) + 2 * 2^#S := by
  have w := sum_le_sum (s:=P) (fun X x => charge_short a s x)
  simp only [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,sum_boole,← mul_sum] at w
  unfold shortRows
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^#V)
  nlinarith only [w,Nat.mul_le_mul_left (2 * 2^#S) (allotted a)]

lemma twice (a : Representation P V V f) (S : Finset α) :
    #P * (#S+2) ≤ (∑ X ∈ P, #X) + (∑ X ∈ P, #(V \ f X)) + 2 * 2^#S := by
  have w := sum_le_sum (s:=P) (fun X x => linear_row a x (#S+1))
  simp only [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,pow_succ] at w
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^#V)
  nlinarith only [w,Nat.mul_le_mul_left (2*2^#S) (allotted a)]

end Frankl.AverageGap
