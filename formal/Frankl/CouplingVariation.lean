module
public import Frankl.CouplingCost

/-!
# Total variation and a centered second moment

Divergence is measured in nats. The reference has positive mass on its alphabet.
-/
@[expose] public section
noncomputable section
namespace Frankl.CouplingVariation
open Real Finset CouplingCost

variable {I J : Type*} [Fintype I] [Fintype J]

private def slope (x : ℝ) := log x - (3/2)*(1-9/(x+2)^2)
private def residual (x : ℝ) := x * log x - x + 1 - (3/2)*(x-1)^2/(x+2)

private theorem increasing : MonotoneOn slope (Set.Ioi 0) := by
  have der (x : ℝ) (hx : 0 < x) :
      HasDerivAt slope ((x-1)^2*(x+8)/(x*(x+2)^3)) x := by
    have t : 0 < x+2 := by linarith
    have X := hasDerivAt_id' x
    have Y := (X.add_const 2).pow 2
    have Z := (hasDerivAt_const (x := x) (c := (9:ℝ))).div Y (show (x+2)^2 ≠ 0 by positivity)
    convert (hasDerivAt_log hx.ne').sub ((Z.const_sub 1).const_mul (3/2)) using 1
    · funext y; simp [slope]
    simp only [Pi.pow_apply]
    field_simp
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun x hx => (der x hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun x hx => (der x hx).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx
    rw [(der x hx).deriv]
    have h : 0 < x := hx
    positivity

private theorem residual_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt residual (slope x) x := by
  have t : 0 < x+2 := by linarith
  have X := hasDerivAt_id' x
  have Y := (((X.sub_const 1).pow 2).const_mul (3/2)).div (X.add_const 2) t.ne'
  convert (((X.mul (hasDerivAt_log hx.ne')).sub X).add_const 1).sub Y using 1
  · funext y; simp [residual]
  simp only [Pi.pow_apply]
  unfold slope
  field_simp
  ring

private theorem residual_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ residual x := by
  have hz : slope 1 = 0 := by norm_num [slope]
  have ht : residual 1 = 0 := by norm_num [residual]
  rcases h.eq_or_lt with h|h
  · subst x; norm_num [residual]
  rcases le_total x 1 with hx|hx
  · have mono : AntitoneOn residual (Set.Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      · exact fun y hy => (residual_deriv y hy.1).continuousAt.continuousWithinAt
      · exact fun y hy =>
          (residual_deriv y (interior_subset hy).1).differentiableAt.differentiableWithinAt
      · intro y hy
        have m := interior_subset hy
        rw [(residual_deriv y m.1).deriv, ← hz]
        exact increasing m.1 zero_lt_one m.2
    rw [← ht]
    exact mono ⟨h,hx⟩ ⟨zero_lt_one,le_rfl⟩ hx
  · have mono : MonotoneOn residual (Set.Ici 1) := by
      have pos {y : ℝ} (hy : y ∈ Set.Ici (1:ℝ)) : 0 < y := lt_of_lt_of_le zero_lt_one hy
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      · exact fun y hy => (residual_deriv y (pos hy)).continuousAt.continuousWithinAt
      · exact fun y hy =>
          (residual_deriv y (pos (interior_subset hy))).differentiableAt.differentiableWithinAt
      · intro y hy
        have m := interior_subset hy
        rw [(residual_deriv y (pos m)).deriv, ← hz]
        exact increasing zero_lt_one (pos m) m
    rw [← ht]
    exact mono Set.self_mem_Ici hx hx

theorem rational_bound {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    3*((p-q)^2 / (q+2*p)) ≤ 2 * (q*log (q/p)-q+p) := by
  have t := residual_nonneg (div_nonneg hq hp.le)
  unfold residual at t
  have h : 0 < q+2*p := by linarith
  field_simp at t ⊢
  linarith only [t]

theorem pinsker (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 ≤ q i)
    (p1 : ∑ i, p i = 1) (q1 : ∑ i, q i = 1) :
    2*(∑ i, max (q i-p i) 0)^2 ≤ ∑ i, q i * log (q i / p i) := by
  have w (i : I) : 0 < q i+2*p i := by linarith [hp i,hq i]
  have h := weighted_square (fun i => |p i - q i|) (fun _ => 1)
    (fun i => q i+2*p i) w
  simp only [one_pow, mul_one,sq_abs, sum_add_distrib, ← mul_sum, p1,q1] at h
  have b (i : I) : |p i - q i| = p i - q i + 2 * max (q i - p i) 0 := by
    rcases le_total (p i) (q i) with k|k
    · rw [abs_of_nonpos (sub_nonpos.mpr k),max_eq_left (sub_nonneg.mpr k)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr k),max_eq_right (sub_nonpos.mpr k)]
      ring
  simp only [b,sum_add_distrib,sum_sub_distrib,← mul_sum,p1,q1,sub_self,zero_add] at h
  have a := sum_le_sum (s := univ) (fun i _ => rational_bound (hp i) (hq i))
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_sub_distrib,p1,q1,sub_add_cancel] at a
  linarith only [h,a]

/-- The cost can be turned off separately for each row of the coupling. -/
theorem center (w f : I → J → ℝ) (p g : I → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (mass : ∀ i, ∑ j, w i j = p i)
    (choice : ∀ i, g i = 0 ∨ p i*g i = ∑ j, w i j * f i j) :
    ∑ i, p i * (g i-3)^2 ≤
    ∑ i, ∑ j, w i j * (9 + max (f i j * (f i j-6)) 0) := by
  apply sum_le_sum
  intro i _
  rcases choice i with h|h
  · rw [h, ← mass i,sum_mul]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hw i j)
    linarith only [le_max_right (f i j*(f i j-6)) 0]
  have b (j : J) : w i j * (9+2*(g i-3)*f i j-(g i)^2) ≤
      w i j * (9 + max (f i j*(f i j-6)) 0) := by
    apply mul_le_mul_of_nonneg_left _ (hw i j)
    linarith only [le_max_left (f i j*(f i j-6)) 0,sq_nonneg (f i j-g i)]
  have x := sum_le_sum (s := univ) (fun j _ => b j)
  apply le_trans _ x
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    show ∀ j, w i j * ((2*g i-2*3)*f i j) = (2*g i-2*3)*(w i j*f i j)
      from fun j => by ring,← mul_sum, ← sum_mul,mass,←h]
  linarith

end Frankl.CouplingVariation
