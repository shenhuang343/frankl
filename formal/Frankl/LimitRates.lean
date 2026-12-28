module

public import Frankl.SplitLimit

/-!
# Rate bounds with and without midpoint convexity
-/

@[expose] public section
namespace Frankl.SplitLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : ℕ → ℝ} {c z : ℝ}

noncomputable def excess (D : ℕ → ℝ) (c : ℝ) (k : ℕ) :=
  D (2^k) - 2^k*(k/2+c)

lemma Lower.test (s : Lower D c z) (r : ℝ) {k : ℕ} (p : 2 ≤ k) :
    (c-r)*2^k - z ≤ excess D r k := by
  have n : 3 ≤ 2^k := le_trans (show 3 ≤ 2^2 by decide)
    (Nat.pow_le_pow_right (by decide) p)
  have h := s (2^k) n
  push_cast at h
  rw [log_dyadic] at h
  unfold excess
  linarith only [h]

lemma Test.convex_sum (p : Test D) (s : Midpoints D) (n : ℕ) :
    excess D (53/48) (n+3) ≤ excess D (53/48) 3+5*(n:ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := p.three_steps s n
    have e : 8*2^n=2^(n+3) := by ring
    have g : 16*2^n=2^(n+1+3) := by ring
    rw [e,g] at h
    unfold excess at ih ⊢
    push_cast at ih ⊢
    simp only [pow_add (2:ℝ)] at ih ⊢
    linarith only [h,ih]

lemma Test.general_sum (p : Test D) (n : ℕ) :
    excess D (281/252) (2*n+4) ≤ excess D (281/252) 4+5*(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := p.five_steps (2*n)
    have e : 16*2^(2*n)=2^(2*n+4) := by ring
    have g : 64*2^(2*n)=2^(2*(n+1)+4) := by ring
    rw [e,g] at h
    unfold excess at ih ⊢
    push_cast at h ih ⊢
    rw [show (2:ℝ)^(2*(n+1)+4)=64*2^(2*n) by ring]
    rw [show (2:ℝ)^(2*n+4)=16*2^(2*n) by ring] at ih
    linarith only [h,ih]



lemma growth (n : ℕ) : (n:ℝ)^2 ≤ 2*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ (2:ℝ)]
    by_cases s : n < 3
    · rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with h|h|h <;> norm_num [h]
    have v : 3 ≤ (n:ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    nlinarith only [v,ih,mul_nonneg (show 0 ≤ (n:ℝ)-3 by linarith) (Nat.cast_nonneg n)]

lemma rate_limit {f : ℕ → ℕ} {x B : ℝ} (d : ∀ n, n ≤ f n)
    (q : ∀ n : ℕ, x*2^(f n) ≤ B + 5*n) : x ≤ 0 := by
  by_contra! p
  obtain ⟨n,h⟩ := exists_nat_gt (max 1 (2*(|B|+5)/x))
  have a : 1 ≤ (n:ℝ) := (le_max_left ..).trans h.le
  have b := (div_lt_iff₀ p).mp ((le_max_right ..).trans_lt h)
  have c := mul_lt_mul_of_pos_right b (show 0 < (n:ℝ) by linarith)
  have g : (n:ℝ)^2 ≤ 2*2^(f n) :=
    (growth n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (d n)) (by norm_num))
  have y := mul_le_mul_of_nonneg_left g p.le
  have v := mul_le_mul_of_nonneg_left a (abs_nonneg B)
  linarith only [v,y,c,q n,le_abs_self B]

/-- Any such midpoint-convex lower bound has slope at most 53/48 above Reimer. -/
theorem convex_cap (p : Test D) (s : Midpoints D) (l : Lower D c z) : c ≤ 53/48 := by
  apply sub_nonpos.mp
  apply rate_limit (f:=fun n => n+3) (B:=excess D (53/48) 3+z) (by intro;omega)
  intro n
  have a := l.test (53/48) (k:=n+3) (by omega)
  have y := p.convex_sum s n
  linarith only [a,y,Nat.cast_nonneg (α:=ℝ) n]

/-- A five-step comparison without any convexity or homogeneity hypothesis. -/
theorem general_cap (p : Test D) (l : Lower D c z) : c ≤ 281/252 := by
  apply sub_nonpos.mp
  apply rate_limit (f:=fun n => 2*n+4) (B:=excess D (281/252) 4+z) (by intro;omega)
  intro n
  have a := l.test (281/252) (k:=2*n+4) (by omega)
  have y := p.general_sum n
  linarith only [a,y]


end Frankl.SplitLimit
