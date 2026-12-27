module
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The entropy defect is a Gram kernel

The series has the same coefficients in both arguments. In particular
a diagonal estimate suffices even for the mixed pair of forecasts.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalGram
open Real Set Filter Topology

def weight (n : ℕ) : ℝ := 1 / (((n:ℝ)+1)*(n+2))
def J (x : ℝ) : ℝ := x + (1-x)*log (1-x)
def deficit (x y : ℝ) : ℝ := x*binEntropy y + y*binEntropy x - binEntropy (x*y)

lemma weight_sum : HasSum weight 1 := by
  let f (n : ℕ) : ℝ := 1/(n+1)
  have id : weight = fun n => f n - f (n+1) := by
    ext n
    simp only [weight, f,Nat.cast_add,Nat.cast_one]
    have a : (n:ℝ)+1+1 = n+2 := by ring
    rw [a]; field_simp; ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (f := weight)
    (fun n => by unfold weight; positivity) _).mpr
  rw [id]
  simp only [Finset.sum_range_sub']
  simpa [f] using (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma series {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => weight n * x^(n+2)) (J x) := by
  rcases hx.2.eq_or_lt with h|h
  · subst x; simpa [J] using weight_sum
  have a := hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hx.1).trans_lt h)
  have b := (hasSum_nat_add_iff' 1).mpr a
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at b
  have j : J x = x*(-log (1-x)) - (-log (1-x)-x) := by unfold J; ring
  rw [j]
  apply ((a.mul_left x).sub b).congr_fun
  intro n
  simp only [weight,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1=n+2 by ring]
  rw [show x^(n+2)=x^(n+1)*x by ring]
  field_simp
  ring

lemma defect_j (x y : ℝ) :
    deficit x y = x*y - x*J y - y*J x + J (x*y) := by
  by_cases h : x = 0
  · simp [h,deficit,J]
  by_cases h' : y = 0
  · simp [h',deficit,J]
  simp only [deficit, binEntropy_eq_negMulLog_add_negMulLog_one_sub, J, negMulLog_def,
    log_mul h h']
  ring

lemma gram {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => weight n * ((x-x^(n+2))*(y-y^(n+2)))) (deficit x y) := by
  have h : x*y ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  rw [defect_j]
  have u := ((((weight_sum.mul_left (x*y)).sub ((series hy).mul_left x)).sub
    ((series hx).mul_left y)).add (series h))
  rw [mul_one] at u
  apply u.congr_fun
  intro n
  rw [mul_pow]
  ring

lemma quadratic {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (u v : ℝ) :
    0 ≤ u^2*deficit x x - 2*u*v*deficit x y + v^2*deficit y y := by
  apply HasSum.nonneg _ ((((gram hx hx).mul_left (u^2)).sub
    ((gram hx hy).mul_left (2*u*v))).add ((gram hy hy).mul_left (v^2)))
  intro n
  have a : 0 ≤ weight n := by unfold weight; positivity
  linarith only [mul_nonneg a (sq_nonneg (u*(x-x^(n+2))-v*(y-y^(n+2))))]

lemma diagonal {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ deficit x x := by
  simpa using quadratic hx hx 1 0

theorem comparison {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    deficit x y ≤ √(deficit x x) * √(deficit y y) := by
  rcases hx.1.eq_or_lt with h|h
  · simp [← h,deficit]
  rcases hx.2.eq_or_lt with h'|h'
  · simp [h',deficit]
  have p : 0 < deficit x x := by
    have a := (gram hx hx).summable
    have b := (gram hx hx).tsum_eq
    rw [← b]
    refine a.tsum_pos ?_ 0 ?_
    · intro n
      rw [← sq]
      unfold weight
      positivity
    · have k : 0 < x-x^2 := by nlinarith
      norm_num [weight]
      positivity
  rw [← sqrt_mul p.le]
  apply le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left _ p
  linarith only [quadratic hx hy (deficit x y) (deficit x x)]

end Frankl.SignalGram
