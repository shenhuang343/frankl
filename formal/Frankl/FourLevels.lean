module

public import Frankl.RoundedEdges

/-!
# Four test weights from degree and incidence counts
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

structure Plan where
  k : ℝ
  a : ℝ
  h : ℝ
  D : ℝ
  x : ℝ
  y : ℝ
  t₀ : ℝ
  t₁ : ℝ
  L₀ : ℝ
  L₁ : ℝ

variable (p : Plan)

noncomputable def Plan.value (s : ℝ) := p.x+(p.y-p.x)*s
noncomputable def Plan.t (s : ℝ) := p.t₀+(p.t₁-p.t₀)*s
noncomputable def Plan.L (u : ℝ) := p.L₀+(p.L₁-p.L₀)*u
noncomputable def Plan.T (u : ℝ) := p.k*p.x+(p.h+u)*(p.y-p.x)
noncomputable def Plan.G (u : ℝ) := 2*(p.T u+p.L u)+1
noncomputable def Plan.A (u : ℝ) := p.T u^2-p.L u*(p.L u+1)
noncomputable def Plan.change := p.G 1-p.G 0
noncomputable def Plan.U (s : ℝ) :=
  p.G 0*(p.a+s)-(p.D+(p.a+s))*(2*p.value s+1)+p.change*(p.t s+1)
noncomputable def Plan.C (s : ℝ) :=
  -(p.D+(p.a+s))*p.value s^2-p.U s*p.t s
noncomputable def Plan.W :=
  p.A 1-p.A 0+(p.k-p.h-1)*p.U 0+(p.h+1)*p.U 1
noncomputable def Plan.unitPay := p.C 1-p.C 0+(p.a+1)*p.W
noncomputable def Plan.rate := p.A 0-p.h*p.W+p.k*p.unitPay
noncomputable def Plan.bill := p.a*p.unitPay-p.C 0
noncomputable def Plan.flag (s t : ℝ) : ℝ := if p.t s < t then 1 else 0
noncomputable def Plan.score (s t : ℝ) := p.value s+p.flag s t

structure Plan.Valid : Prop where
  pos : 0 < p.x
  order : p.x ≤ p.y
  ratio : 3*(p.y+1) ≤ 4*p.x
  threshold : ∀ s : ℝ, s = 0 ∨ s = 1 → ∃ n : ℤ, p.t s = n
  integers : ∀ u : ℝ, (∃ m : ℤ, u = m) → ∃ n : ℤ, p.L u = n
  limits : ∀ s : ℝ, s = 0 ∨ s = 1 → 0 ≤ p.U s ∧ p.U s ≤ p.change
  side : 2*p.y+1 ≤ p.G 0
  low : p.G 0-2*p.x-1 ≤ p.unitPay+p.x^2
  high : p.unitPay+p.y^2 ≤ p.W
  edge : 0 ≤ (p.y-p.x)^2-(p.L₁-p.L₀)^2+p.U 1-p.U 0

lemma Plan.gamma (u : ℝ) : p.G u = p.G 0+p.change*u := by
  unfold Plan.change Plan.G Plan.T Plan.L
  ring

lemma Plan.value_one : p.value 1 = p.y := by rw [Plan.value]; ring
lemma Plan.value_zero : p.value 0 = p.x := by rw [Plan.value]; ring

lemma Plan.flag_cases (s t : ℝ) : p.flag s t = 0 ∨ p.flag s t = 1 := by
  unfold Plan.flag
  split <;> simp

variable {p} {J s t : ℝ}

lemma Plan.Valid.range (q : p.Valid) (b : s = 0 ∨ s = 1) (t : ℝ) :
    p.x ≤ p.score s t ∧ p.score s t ≤ p.y+1 := by
  unfold Plan.score
  have z := p.flag_cases s t
  rcases b with rfl|rfl
  · rw [p.value_zero]
    rcases z with a|a <;> constructor <;> linarith only [a,q.order]
  rw [p.value_one]
  rcases z with a|a <;> constructor <;> linarith only [a,q.order]

lemma Plan.Valid.pay (q : p.Valid) (b : s = 0 ∨ s = 1) (i : ∃ n : ℤ, t = n) :
    p.U s * (t-p.t s) ≤
      (p.G 0*(p.a+s)+p.change*t-(p.D+(p.a+s))*(2*p.value s+1))*p.flag s t := by
  obtain ⟨g,h⟩ := q.limits s b
  unfold Plan.flag
  split
  next a =>
    have y : p.t s+1 ≤ t := by
      obtain ⟨u,r⟩ := i
      obtain ⟨n,l⟩ := q.threshold _ b
      rw [l,r] at a ⊢
      have e : n < u := by exact_mod_cast a
      exact_mod_cast (show n+1 ≤ u by omega)
    have v := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr y)
    unfold Plan.U at v ⊢
    linarith only [v]
  next a =>
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos g (sub_nonpos.mpr (le_of_not_gt a))

lemma Plan.Valid.baseline (q : p.Valid) (z : s = 0 ∨ s = 1)
    (i : ∃ n : ℤ, t = n) :
    p.C s + p.U s*t ≤
      (p.G 0*(p.a+s)+p.change*t)*p.flag s t -
        (p.D+(p.a+s))*p.score s t^2 := by
  have h := q.pay z i
  rw [Plan.C,Plan.score]
  rcases p.flag_cases s t with a|a <;> rw [a] at h ⊢ <;> linarith only [h]

lemma Plan.Valid.point (q : p.Valid)
    (lo : s = 0 ∧ J ≤ p.a ∨ s = 1 ∧ p.a+1 ≤ J)
    (i : ∃ n : ℤ, t = n) :
    J*p.unitPay-p.bill ≤
      (p.G 0*J+p.change*t)*p.flag s t+p.W*J*s-p.U s*t-(p.D+J)*p.score s t^2 := by
  have h := q.baseline (lo.imp And.left And.left) i
  have b : p.C 1-p.C 0+(p.a+1)*p.W = p.unitPay := rfl
  rw [Plan.bill]
  unfold Plan.score at h ⊢
  rcases lo with ⟨rfl,j⟩|⟨rfl,j⟩
  · rw [p.value_zero] at h ⊢
    have l := mul_le_mul_of_nonneg_right q.low (sub_nonneg.mpr j)
    have d : 0 ≤ (p.G 0-2*p.x-1)*(p.a-J) :=
      mul_nonneg (by linarith only [q.side,q.order]) (sub_nonneg.mpr j)
    rcases p.flag_cases 0 t with w|w <;> rw [w] at h ⊢ <;> linarith only [h,l,d,b]
  rw [p.value_one] at h ⊢
  have l := mul_le_mul_of_nonneg_right q.high (sub_nonneg.mpr j)
  have d : 0 ≤ (p.G 0-2*p.y-1)*(J-(p.a+1)) :=
    mul_nonneg (by linarith only [q.side]) (sub_nonneg.mpr j)
  rcases p.flag_cases 1 t with w|w <;> rw [w] at h ⊢ <;> linarith only [h,l,d,b]

lemma Plan.Valid.edge_payment (q : p.Valid) (u n : ℝ)
    (g : ∃ j : ℤ, u = j) (a : 0 ≤ u*(u-1)) (z : ∃ i : ℤ, n = i) :
    p.G u*n+p.W*(p.h+u)-
      (p.k*p.U 0+(p.h+u)*(p.U 1-p.U 0))*u ≤
      (p.T u+n)^2-p.A 0+p.h*p.W := by
  obtain ⟨j,r⟩ := q.integers u g
  obtain ⟨i,b⟩ := z
  have h : 0 ≤ (n-p.L u)*(n-p.L u-1) := by
    have v : (i-j)*(i-j-1) ≥ 0 := by
      rcases le_or_gt i j with e|e
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      exact mul_nonneg (by omega) (by omega)
    rw [b,r]
    exact_mod_cast v
  have w := mul_nonneg q.edge a
  unfold Plan.W Plan.A Plan.G Plan.T Plan.L at *
  linarith only [h,w]

end Frankl.FourLevels
