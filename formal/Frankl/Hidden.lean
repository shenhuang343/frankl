module

public import Frankl.Collision

/-!
# Hidden labels and the cost of the top singleton

These are algebraic implications. The conditional entropy inequalities
and the choice of experiments are hypotheses of the theorems.
-/

@[expose] public section
noncomputable section
namespace Frankl.Hidden
open Frankl.Finite (K b base rho)
open Frankl.Collision (α)

def co : ℝ := 1316/10000
def gamma : ℝ := 123628/1000000
def zeta : ℝ := gamma*(1+co)

/-- The visible record still uses the ordinary shift bits. The hidden
label enters H' and the finer conditioning of the core output. -/
theorem hidden_comparison {H T D M Z Z' HZ Δ H' C U I aux core tail : ℝ}
    (section_loss : H' = H-I-M)
    (shift_condition : M ≤ D)
    (union_condition : Z' ≤ Z)
    (chain : HZ = Z + 2*D - Δ)
    (payment : U ≤ co*(H-T) - (1+co)*H' + Z')
    (core_lower : rho*(H-T) ≤ core + gamma*U)
    (tail_lower : rho*T + gamma*(Δ-(1-co)*D-co*T) ≤ tail)
    (upper : core+tail ≤ C-H + (b-gamma)*(HZ-H) - aux)
    (slack : 0 ≤ aux) :
    rho*H ≤ C-H+b*(HZ-H)+zeta*I := by
  have h : U ≤ HZ-H+Δ-(1-co)*D-co*T+(1+co)*I := by
    unfold co at payment ⊢
    linarith only [section_loss,shift_condition,union_condition,chain,payment]
  have hg : 0 ≤ gamma := by unfold gamma; norm_num
  unfold zeta
  linarith only [mul_le_mul_of_nonneg_left h hg,core_lower,tail_lower,upper,slack]

/-- The empty-row switch, including the division of information cost by t. -/
theorem empty_switch {H U V I t P : ℝ} (ht : 0 < t) (eq : t*P = base)
    (score : rho * (t*H) ≤
       3/2*t*(1-t)*H+t^2*V-t*H +
       b*(2*t*(1-t)*H+t^2*U-t*H) + zeta*(t*I)) :
    b*(H-U)+(H-V) ≤ K*((P-α)/α)*H + zeta/t*I := by
  have one : t*(b*(H-U)+(H-V)) ≤ (K*(1-t)-rho)*H+zeta*I := by
    apply le_of_mul_le_mul_left _ ht
    unfold Frankl.Finite.K
    linarith only [score]
  have coeff : K*(1-t)-rho = t*(K*((P-α)/α)) := by
    unfold K b rho α
    unfold base at eq
    linarith only [eq]
  rw [coeff] at one
  apply le_of_mul_le_mul_left _ ht
  refine one.trans_eq ?_
  field_simp

/-- When one switch gives the top, the two real arms may have a
nonuniform union. Only the ambient log-size L is used for this term. -/
theorem top_switch {H U V I r L : ℝ} (hr : 0 < r)
    (score : rho*(r*H) ≤
      r*(1-r)/2*L+r^2*V-r*H + b*(r^2*U-r*H)+zeta*(r*I)) :
    b*(H-U)+(H-V) ≤ (K-(K+rho)/r)*H + zeta/r*I +
      (1-r)/(2*r)*(L-H) := by
  have one : r*(b*(H-U)+(H-V)) ≤
      (r*K-(K+rho))*H + zeta*I + (1-r)/2*(L-H) := by
    apply le_of_mul_le_mul_left _ hr
    unfold K
    linarith only [score]
  apply le_of_mul_le_mul_left _ hr
  refine one.trans_eq ?_
  field_simp

lemma switch_coeff {P r : ℝ} (hr : 0 < r) (hp : P ≤ 1)
    (eq : r*(1-P) = 1-base) :
    K-(K+rho)/r ≤ K*((P-α)/(1-α)) ∧ (1-r)/(2*r) = (base-P)/(2*(1-base)) := by
  have ha : 0 < 1-base := by unfold base; norm_num
  have he : (K+rho)/r = (K+rho)*(1-P)/(1-base) := by
    rw [div_eq_div_iff hr.ne' ha.ne']
    linarith only [congrArg (fun x => (K+rho)*x) eq]
  constructor
  · rw [he]
    norm_num [K,b,rho,base,α]
    linarith
  · rw [div_eq_div_iff (by positivity) (by positivity)]
    linarith only [eq]

/-- Paying for variance and retaining the extra term from the top. -/
theorem input_cost {D₀ D v L E I F G g z w : ℝ}
    (hd : D ≤ D₀ - 3/10*v)
    (hI : I ≤ E-D) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hv : 0 ≤ v)
    (coeff : 42/100 ≤ (1+b-K*g-z)*(3/10))
    (ent : b*(F-D)+(G-D) ≤ K*g*(L-D)+z*I+w*D) :
    b*F+G+42/100*v ≤ K*g*(L-D₀)+(1+b)*D₀+z*(E-D₀)+w*D₀ := by
  have hn : 0 ≤ 1+b-K*g-z+w := by linarith
  have he := mul_le_mul_of_nonneg_left hd hn
  linarith only [he,ent,mul_le_mul_of_nonneg_left hI hz,
    mul_le_mul_of_nonneg_right coeff hv,mul_nonneg hw hv]

/-- Moment combination in the ordinary exponential test, including
the cubic correction from the third moment. -/
theorem cubic_expectation {A k m e r t z₁ z₂ z₃ : ℝ}
    (mom1 : z₁=r) (mom2 : z₂=r) (mom3 : z₂-z₃=(1-r)*t) :
    1+(A+k)*z₁+(m-A-k-e)*z₂+e*z₃ =
      1+r*m-e*(1-r)*t := by
  linarith only [congrArg (fun z => (A+k)*z) mom1,congrArg (fun z => (m-A-k)*z) mom2,
    congrArg (fun z => e*z) mom3]

theorem scaled_expectation {A k m e r t z₁ z₂ z₃ y : ℝ}
    (hy : 0 < y) (mom1 : z₁=r) (mom2 : z₂=r) (mom3 : z₂-z₃=(1-r)*t) :
    1+(A+k)*z₁/y+(m-A-k-e)*z₂/y^2+e*z₃/y^3 =
      1+r*(m-(1-y)*(A+k)+(1/y-1)*e)/y^2-e*(1-r)*t/y^3 := by
  subst z₁ z₂
  rw [show z₃ = r-(1-r)*t by linarith only [mom3]]
  field_simp
  ring

lemma moment_cancellation {c k e H b : ℝ} (hb : 0 < b) (hH : 0 < H)
    (he : b*c*k*H ≤ e) : k*c/b^2 ≤ e/(b^3*H) := by
  field_simp
  linarith only [he]

lemma posterior_variance {p v s d u : ℝ} (hp : p < 1) (hv : v = 1-p)
    (mean : d = p*v - s)
    (upper : 2*(u-(1-2*p)*d) ≤ p*(3*p-1)) :
    (2*v*s+u)/v^2 ≤ p*((4*p^2-3*p+1)/(2*v^2))+s/v^2 := by
  have h : 0 < v := by linarith
  subst d
  field_simp
  rw [hv] at upper ⊢
  linarith

end Frankl.Hidden
