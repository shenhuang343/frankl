module

public import Frankl.CutMix

/-!
# Four integer mixtures and their endpoint checks
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {z γ T : ℝ}

noncomputable def twoBill (γ : ℝ) :=
  mix (4/6) (bill 2 γ (1/2^0))
    (mix (1/2) (bill 2 γ (1/2^1))
    (bill 2 γ (1/2^2)))

lemma two_valid (q : Priced C T γ) (r : Rates z γ) :
    Valid C 2 T (twoBill γ) := by
  unfold twoBill
  exact blend (valid_bill q r 2 (regular_pow 0 (by decide)))
    (blend (valid_bill q r 2 (regular_pow 1 (by decide)))
    (valid_bill q r 2 (regular_pow 2 (by decide)))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

lemma two_checks (r : Rates z γ) : Checks (twoBill γ) (5/36*z) := by
  constructor
  · linarith only [r.lo]
  intro k h
  have q : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [twoBill,mix,bill,tau,min_def,max_def] <;>
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

noncomputable def oneBill (γ : ℝ) :=
  mix (12/40) (bill 1 γ (1/2^0))
    (mix (5/28) (bill 1 γ (1/2^1))
    (mix (7/23) (bill 1 γ (1/2^2))
    (mix (8/16) (bill 1 γ (1/2^3))
    (bill 1 γ (1/2^4)))))

lemma one_valid (q : Priced C T γ) (r : Rates z γ) :
    Valid C 1 T (oneBill γ) := by
  unfold oneBill
  exact blend (valid_bill q r 1 (regular_pow 0 (by decide)))
    (blend (valid_bill q r 1 (regular_pow 1 (by decide)))
    (blend (valid_bill q r 1 (regular_pow 2 (by decide)))
    (blend (valid_bill q r 1 (regular_pow 3 (by decide)))
    (valid_bill q r 1 (regular_pow 4 (by decide)))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

lemma one_checks (r : Rates z γ) : Checks (oneBill γ) (23/500*z) := by
  constructor
  · linarith only [r.lo]
  intro k h
  have q : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [oneBill,mix,bill,tau,min_def,max_def] <;>
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

noncomputable def zeroBill (γ : ℝ) :=
  mix (6/48) (bill 0 γ (1/2^2))
    (mix (8/42) (bill 0 γ (1/2^3))
    (mix (9/34) (bill 0 γ (1/2^4))
    (mix (11/25) (bill 0 γ (1/2^5))
    (mix (12/14) (bill 0 γ (1/2^6))
    (bill 0 γ 0)))))

lemma zero_valid (q : Priced C T γ) (r : Rates z γ) :
    Valid C 0 T (zeroBill γ) := by
  unfold zeroBill
  exact blend (valid_bill q r 0 (regular_pow 2 (by decide)))
    (blend (valid_bill q r 0 (regular_pow 3 (by decide)))
    (blend (valid_bill q r 0 (regular_pow 4 (by decide)))
    (blend (valid_bill q r 0 (regular_pow 5 (by decide)))
    (blend (valid_bill q r 0 (regular_pow 6 (by decide)))
    (valid_bill q r 0 regular_zero)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

lemma zero_checks (r : Rates z γ) : Checks (zeroBill γ) (1/80*z) := by
  constructor
  · linarith only [r.lo]
  intro k h
  have q : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [zeroBill,mix,bill,tau,min_def,max_def] <;>
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

noncomputable def negativeBill (γ : ℝ) :=
  mix (1/4) (bill (-1) γ (1/2^5))
    (mix (1/3) (bill (-1) γ (1/2^6))
    (bill (-1) γ 0))

lemma negative_valid (q : Priced C T γ) (r : Rates z γ) :
    Valid C (-1) T (negativeBill γ) := by
  unfold negativeBill
  exact blend (valid_bill q r (-1) (regular_pow 5 (by decide)))
    (blend (valid_bill q r (-1) (regular_pow 6 (by decide)))
    (valid_bill q r (-1) regular_zero)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

lemma negative_checks (r : Rates z γ) : Checks (negativeBill γ) (1/192*z) := by
  constructor
  · linarith only [r.lo]
  intro k h
  have q : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [negativeBill,mix,bill,tau,min_def,max_def] <;>
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

end Frankl.Truncation
