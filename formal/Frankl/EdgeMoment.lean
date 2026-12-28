module

public import Frankl.ExpansionGap
public import Frankl.RateControl

/-!
# A non-completeness criterion from two moments of the incidence counts
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β : Type*} {L : Finset α} {T : Finset β}
  {M : α → α → ℝ} {N : α → β → ℝ} {J w e : α → ℝ} {D F t : ℝ}

noncomputable def outSum (L : Finset α) (N : α → β → ℝ) (e : α → ℝ) (j : β) :=
  ∑ i ∈ L, N i j * e i

noncomputable def backSum (T : Finset β) (N : α → β → ℝ) (y : β → ℝ) (i : α) :=
  ∑ j ∈ T, N i j * y j

def Factors (L : Finset α) (T : Finset β) (M : α → α → ℝ) (N : α → β → ℝ) (J : α → ℝ) :=
  ∀ i ∈ L, ∀ j ∈ L, M i j = (∑ v ∈ T, N i v*N j v) - if i=j then J i else 0

noncomputable def shifted (L : Finset α) (M : α → α → ℝ) (D F : ℝ) (w : α → ℝ) :=
  fun i => F*w i + residual L M D w i

noncomputable def miss (L : Finset α) (T : Finset β) (N : α → β → ℝ) (t : ℝ)
    (e : α → ℝ) := fun i => backSum T N (outSum L N e) i - t*e i

lemma Factors.symmetric (v : Factors L T M N J) : SelfAdjointOn L M := by
  intro i hi j hj
  rw [v i hi j hj,v j hj i hi]
  have s := sum_congr (s₁:=T) rfl (fun x _ => mul_comm (N i x) (N j x))
  rw [s]
  by_cases e : i = j
  · subst j; rfl
  simp only [e,Ne.symm e,ite_false]

lemma Factors.apply (v : Factors L T M N J) (hi : i ∈ L) (e : α → ℝ) :
    applyTo L M e i = backSum T N (outSum L N e) i - J i*e i := by
  have s := sum_congr (s₁:=L) rfl fun j hj => congrArg (fun x => x*e j) (v i hi j hj)
  rw [applyTo,s]
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,hi,ite_true,
    sum_mul,mul_assoc,backSum,outSum,mul_sum]
  rw [sum_comm]

omit [DecidableEq α] in
lemma back_pair (L : Finset α) (T : Finset β) (N : α → β → ℝ) (e : α → ℝ) :
    productSum L e (backSum T N (outSum L N e)) = squares (outSum L N e) T := by
  rw [productSum,squares]
  simp only [backSum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sq]
  conv => rhs; lhs; rw [outSum]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring



lemma Factors.shift (v : Factors L T M N J) (eq : e = residual L M D w) (hi : i ∈ L)
    (F : ℝ) :
    residual L M D (shifted L M D F w) i =
      backSum T N (outSum L N e) i + (F-D-J i)*e i := by
  unfold shifted
  rw [residual_line,← eq]
  conv => lhs; rhs; rw [DegreeBound.residual,v.apply hi]
  ring

omit [DecidableEq α] in
lemma shift_quad (v : SelfAdjointOn L M) (eq : e = residual L M D w) (F : ℝ) :
    quadratic L M D (shifted L M D F w) =
      F^2*quadratic L M D w+F*squares e L+
      productSum L e (residual L M D (shifted L M D F w)) := by
  have b : productSum L e (residual L M D (shifted L M D F w)) =
      F*productSum L e (residual L M D w)+quadratic L M D e := by
    unfold shifted
    rw [productSum,productSum,quadratic,productSum]
    simp only [residual_line,mul_add,sum_add_distrib,mul_sum]
    rw [eq]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [b]
  unfold shifted
  rw [quadratic_line v,eq,pair_diag]
  ring

lemma Factors.energy (v : Factors L T M N J) (eq : e = residual L M D w)
    (d : ∀ i ∈ L, |F-D-J i+t| ≤ 1) :
    quadratic L M D (shifted L M D F w) ≤
      F^2*quadratic L M D w + (F+1-t)*squares e L + squares (outSum L N e) T := by
  have h : productSum L e (residual L M D (shifted L M D F w)) ≤
      productSum L e (backSum T N (outSum L N e))+(1-t)*squares e L := by
    rw [productSum,productSum,squares,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [v.shift eq hi F]
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (d i hi)).2 (sq_nonneg (e i))]
  rw [back_pair] at h
  rw [shift_quad v.symmetric eq]
  linarith only [h]

lemma Factors.norm (v : Factors L T M N J) (eq : e = residual L M D w)
    (d : ∀ i ∈ L, |F-D-J i+t| ≤ 1) :
    squares (residual L M D (shifted L M D F w)) L ≤
      2*squares (miss L T N t e) L+2*squares e L := by
  unfold squares
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [v.shift eq hi F,miss]
  have m := pow_le_one₀ (abs_nonneg _) (d i hi) (n:=2)
  rw [sq_abs] at m
  linarith only [mul_le_mul_of_nonneg_right m (sq_nonneg (e i)),
    sq_nonneg ((backSum T N (outSum L N e) i-t*e i)-(F-D-J i+t)*e i)]


end Frankl.TwoRounds
