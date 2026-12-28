module

public import Frankl.MomentGap

/-!
# Exact payment identities when the point and edge roundings attain equality
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {p : DegreePlan} {F : ℝ}

noncomputable def intercept (p : DegreePlan) (F s : ℝ) :=
  gain p F s-(p.x+s)*p.level s
noncomputable def gradientAt (p : DegreePlan) (F s : ℝ) :=
  cost p F s+(p.x+s)

lemma pay_point (p : DegreePlan) (f : 0 < F) (s t e : ℝ)
    (u : e = t-p.level s) (a : e^2 = fracVar (p.level s)+tilt (p.level s)*e) :
    F^2*(p.x+s)*e+(2*F-p.D-(p.a+s))*e^2+
      (tilt (p.level 0)*(p.a+s)+jump p*t)*e =
      F^2*(intercept p F s+gradientAt p F s*t) := by
  rw [intercept,gradientAt,adjust_gain,cost,linearCost,coeff,term]
  field_simp
  rw [show t=e+p.level s by linarith only [u]]
  linarith only [congrArg (fun y => (2*F-(p.D+(p.a+s))+jump p)*y) a]

lemma pay_edge (p : DegreePlan) (u y : ℝ) (s : u=0 ∨ u=1)
    (g : y^2 = fracVar (p.level u)+tilt (p.level u)*y) :
    y^2 = fracVar (p.level 0)+diff p*u+(tilt (p.level 0)+jump p*u)*y := by
  rw [g,diff,jump]
  rcases s with rfl|rfl <;> ring

set_option maxHeartbeats 900000 in
lemma pay_total (p : DegreePlan) (f : 0 < F) (n m H R : ℝ)
    (g : H = (p.r+1)*m-p.a*n) (t : R = (p.a+1)*H-p.h*m) :
    F^2*(intercept p F 0*n+(intercept p F 1-intercept p F 0)*H+
      ((p.r-p.h)*gradientAt p F 0+(p.h+1)*gradientAt p F 1)*R)+
      fracVar (p.level 0)*m+diff p*R =
      F^2*(profit p F*m-bill p F*n) := by
  rw [t,g]
  unfold intercept gradientAt profit bill base price unitPay slope fee DegreePlan.level DegreePlan.mid
  field_simp
  ring

omit [DecidableEq α] in
lemma count_bit (L : Finset α) (s : α → ℝ) (h : ∀ i ∈ L, s i = 0 ∨ s i = 1)
    (f g : ℝ → ℝ) (t : α → ℝ) :
    (∑ i ∈ L, (f (s i)+g (s i)*t i)) =
      f 0*#L+(f 1-f 0)*(∑ i ∈ L, s i)+
      g 0*(∑ i ∈ L, t i)+(g 1-g 0)*(∑ i ∈ L, s i*t i) := by
  have a : ∀ i ∈ L, f (s i)+g (s i)*t i =
      f 0+(f 1-f 0)*s i+g 0*t i+(g 1-g 0)*(s i*t i) := by
    intro i hi
    rcases h i hi with b|b <;> rw [b] <;> ring
  rw [sum_congr rfl a]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring



variable {β : Type*} {L : Finset α} {T : Finset β} {N : α → β → ℝ}
  {J t e : α → ℝ} {θ : β → ℝ}

omit [DecidableEq α] in
lemma transpose (L : Finset α) (T : Finset β) (N : α → β → ℝ) (e : α → ℝ)
    (f : β → ℝ) :
    (∑ j ∈ T, f j*outSum L N e j) = ∑ i ∈ L, backSum T N f i * e i := by
  simp only [outSum,backSum,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq α] in
lemma sum_edges (p : DegreePlan) (e : α → ℝ) (N : α → β → ℝ)
    (h : ∀ j ∈ T, θ j = 0 ∨ θ j = 1)
    (d : ∀ i ∈ L, ∑ j ∈ T, N i j = J i)
    (v : ∀ i ∈ L, backSum T N θ i = t i)
    (g : ∀ j ∈ T, outSum L N e j ^ 2 =
      fracVar (p.level (θ j))+tilt (p.level (θ j))*outSum L N e j) :
    squares (outSum L N e) T =
      fracVar (p.level 0)*#T+diff p*(∑ j ∈ T, θ j)+
      ∑ i ∈ L, (tilt (p.level 0)*J i+jump p*t i)*e i := by
  have z := sum_congr (s₁:=T) rfl (fun j hj => pay_edge p _ _ (h j hj) (g j hj))
  rw [squares,z,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    mul_comm (#T:ℝ)]
  congr 1
  rw [transpose L T N e (fun j => tilt (p.level 0)+jump p*θ j)]
  refine sum_congr rfl fun i hi => ?_
  rw [← v i hi,← d i hi]
  simp only [backSum,mul_add,sum_add_distrib,← sum_mul]
  have b : (∑ x ∈ T, N i x * (jump p * θ x)) = jump p * ∑ x ∈ T, N i x * θ x := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [b]
  ring


end Frankl.TwoRounds
