module

public import Frankl.SlotEquality

/-!
# The sufficient threshold recurs as an exact quadratic identity on balanced incidence data
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β : Type*} {L : Finset α} {T : Finset β} {N : α → β → ℝ}
  {J t e w σ : α → ℝ} {θ : β → ℝ} {p : DegreePlan} {F D : ℝ} {M : α → α → ℝ}

lemma energy_eq (v : Factors L T M N J) (eq : e = residual L M D w) (F : ℝ) :
    quadratic L M D (shifted L M D F w) =
      (∑ i ∈ L, (F^2*w i*e i+(2*F-D-J i)*e i^2))+squares (outSum L N e) T := by
  have b : productSum L e (residual L M D (shifted L M D F w)) =
      productSum L e (backSum T N (outSum L N e)) +
      ∑ i ∈ L, (F-D-J i)*e i^2 := by
    rw [productSum,productSum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [v.shift eq hi F]
    ring
  rw [shift_quad v.symmetric eq,b,back_pair,quadratic,← eq,productSum,squares]
  rw [mul_sum,mul_sum,← sum_add_distrib,add_comm (squares (outSum L N e) T),← add_assoc,
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

structure Balanced (L : Finset α) (T : Finset β) (N : α → β → ℝ) (p : DegreePlan)
    (σ t e : α → ℝ) (θ : β → ℝ) : Prop where
  marks : ∀ i ∈ L, σ i = 0 ∨ σ i = 1
  types : ∀ j ∈ T, θ j = 0 ∨ θ j = 1
  degree : ∀ i ∈ L, ∑ j ∈ T, N i j = p.a+σ i
  incident : ∀ i ∈ L, backSum T N θ i = t i
  size : (∑ i ∈ L, σ i) = (p.r+1)* #T-p.a* #L
  total : (∑ j ∈ T, θ j) = (p.a+1)*(∑ i ∈ L, σ i)-p.h* #T
  first : (∑ i ∈ L, t i) = (p.r+1)*(∑ j ∈ T, θ j)
  second : (∑ i ∈ L, σ i*t i) = (p.h+1)*(∑ j ∈ T, θ j)
  value : ∀ i ∈ L, e i = t i-p.level (σ i)
  point : ∀ i ∈ L, e i^2 = fracVar (p.level (σ i))+tilt (p.level (σ i))*e i
  edge : ∀ j ∈ T, outSum L N e j^2 =
    fracVar (p.level (θ j))+tilt (p.level (θ j))*outSum L N e j

omit [DecidableEq α] in
lemma Balanced.points (v : Balanced L T N p σ t e θ) (f : 0 < F) :
    (∑ i ∈ L, (F^2*(p.x+σ i)*e i+(2*F-p.D-(p.a+σ i))*e i^2+
      (tilt (p.level 0)*(p.a+σ i)+jump p*t i)*e i)) + fracVar (p.level 0)* #T+
      diff p*(∑ j ∈ T, θ j) =
    F^2*(profit p F* #T-bill p F* #L) := by
  have h := sum_congr (s₁:=L) rfl fun i hi =>
    pay_point p f _ _ _ (v.value i hi) (v.point i hi)
  rw [h,← mul_sum,count_bit L σ v.marks (intercept p F) (gradientAt p F) t,v.first,v.second,
    ← pay_total p f _ _ _ _ v.size v.total]
  ring

theorem Balanced.energy (v : Balanced L T N p σ t e θ) (f : 0 < F)
    (q : Factors L T M N (fun i => p.a+σ i))
    (x : e = residual L M p.D (fun i => p.x+σ i)) :
    quadratic L M p.D (shifted L M p.D F (fun i => p.x+σ i)) =
      F^2*(profit p F* #T-bill p F* #L) := by
  have a := v.points f
  rw [sum_add_distrib] at a
  rw [energy_eq q x,sum_edges p e N v.types v.degree v.incident v.edge]
  linarith only [a]



theorem Balanced.obstruction {γ : Type*} [DecidableEq γ] [Infinite γ]
    {U : Finset γ} {R : CubeFamily γ} {π : γ → α} {r : ℕ} {b d c x z : ℝ}
    (v : Balanced L T N p σ t e θ) (f : 0 < F)
    (q : Factors L T M N (fun i => p.a+σ i))
    (y : e = residual L M p.D (fun i => p.x+σ i))
    (ne : U.Nonempty) (cv : Covers U R L M π)
    (su : R ⊆ U.powerset) (uf : Uniform R r) (rz : 0 < r)
    (eD : p.D = den r) (cp : 0 < c)
    (ma : ∀ i ∈ L, ∀ j ∈ L, 0 ≤ M i j)
    (row : ∀ i ∈ L, ∑ j ∈ L, M i j ≤ d) (dp : 0 < d)
    (bp : 0 ≤ b) (cuts : BoundCuts L M b)
    (xp : 0 < x) (rate : 4*d*(c+d-p.D) ≤ b^2)
    (center : ∀ i ∈ L, 2*|x-shifted L M p.D F (fun i => p.x+σ i) i| ≤ x)
    (j : ∀ i ∈ L, |F-p.D-(p.a+σ i)+z| ≤ 1)
    (h : c*(F^2*(profit p F* #T-bill p F* #L))+
      2*squares (miss L T N z e) L+2*squares e L < 0) :
    ¬Pass U R ∧ ¬FC U R := by
  obtain ⟨i,hi⟩ := ne
  have a := cv.1 i hi
  have l : 0 < shifted L M p.D F (fun i => p.x+σ i) (π i) := by
    linarith only [xp,center _ a,le_abs_self (x-shifted L M p.D F (fun i => p.x+σ i) (π i))]
  have g := cut_gap ⟨_,a⟩ q.symmetric ma row dp bp cuts xp center rate
  refine cover_nonFC ⟨i,hi⟩ cv su uf rz ?_
  intro w hw
  rw [← eD]
  refine negative_of_gap q.symmetric cp g ?_ ?_ hw
  · exact sum_pos' (fun _ _ => sq_nonneg _) ⟨_,a,sq_pos_of_ne_zero l.ne'⟩
  rw [v.energy f q y]
  linarith only [h,q.norm y j]


end Frankl.TwoRounds
