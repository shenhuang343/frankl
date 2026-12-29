module

public import Frankl.MarginTable

/-!
# Rounding by the relative margin alone
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {C q : ℝ} {r M a : ℕ}

omit [DecidableEq α] in
lemma ceil_share (b : 0 < C) {g : α → ℝ}
    (e : 1 ≤ C*(1-∑ i ∈ X, g i)) (v : ∀ i ∈ X, 0 ≤ g i)
    (l : (#X:ℝ)*C < M) :
    ∑ i ∈ X, ⌈(M:ℝ)*g i⌉₊ < M := by
  have z : (∑ i ∈ X, (⌈(M:ℝ)*g i⌉₊:ℝ)) ≤ ∑ i ∈ X, ((M:ℝ)*g i+1) :=
    sum_le_sum fun i h => (Nat.ceil_lt_add_one
      (mul_nonneg (Nat.cast_nonneg _) (v i h))).le
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at z
  rw [← Nat.cast_lt (α:=ℝ),Nat.cast_sum]
  refine z.trans_lt (lt_of_mul_lt_mul_right ?_ b.le)
  linarith only [l,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg M)]

variable {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β]
  (p : LocalRows r ι α β σ)

lemma LocalRows.margin_grid (h : 2 ≤ r) (b : 0 < C) (l : den r*C ≤ M)
    (t : ∀ x, 1 ≤ C*(1-(∑ i ∈ p.live with p.pt i=x, p.cost i))) :
    p.reduced.grid M := by
  refine ⟨p.reduced_efficient,fun x => ceil_share (g:=p.reduced.cost) b
    ((t x).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (p.fewer x) 1) b.le))
    (fun i _ => p.reduced.cost_nonneg i) ?_⟩
  exact (mul_lt_mul_of_pos_right (p.reduced.degree h p.reduced_efficient x) b).trans_le l

lemma nice_mean {n m f k A y : ℝ} (d : 0 < n) (z : 0 < A) (b : 0 ≤ k)
    (e : A*(m-f) ≤ n) (g : f*k/n ≤ y) : m*k/n ≤ y+k/A := by
  refine le_trans ?_ (add_le_add_left g (k/A))
  rw [← sub_le_iff_le_add',le_div_iff₀ z,← sub_div,div_mul_eq_mul_div,div_le_iff₀ d]
  linarith only [mul_le_mul_of_nonneg_right e b]

end Frankl.FiniteThreshold
