module
public import Frankl.SignalFifth
public import Frankl.SignalRolle

/-!
# The derivatives in the one-variable comparison
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalChain
open Set Real SignalGram SignalFifth SignalRolle

def diagonal (x : ℝ) := deficit x x
def d₁ (x : ℝ) := -2*(x*log (1+x) + (1-x)*log (1-x))
def d₂ (x : ℝ) := 2*(1/(1+x)-log (1+x)+log (1-x))
def d₃ (x : ℝ) := -2/(1+x)^2 - 2/(1+x) - 2/(1-x)
def d₄ (x : ℝ) := 4/(1+x)^3 + 2/(1+x)^2 - 2/(1-x)^2

lemma diagonal_formula {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    diagonal x = (1-x)*((1+x)*log (1+x)+(1-x)*log (1-x)) := by
  have h := hx.1
  have a := sub_pos.mpr hx.2
  unfold diagonal
  rw [defect_j]
  unfold J
  rw [show 1-x*x=(1-x)*(1+x) by ring,log_mul a.ne' (by positivity)]
  ring

lemma first_step : Step diagonal d₁ := by
  intro x hx
  have h := hx.1
  have a := sub_pos.mpr hx.2
  have k : x*x < 1 := by nlinarith [hx.2]
  have X := hasDerivAt_id' x
  have Y := hasDerivAt_binEntropy h.ne' hx.2.ne
  have Z := (hasDerivAt_binEntropy (mul_pos h h).ne' k.ne).comp (h := fun i => i*i) x (X.fun_mul X)
  convert ((X.fun_mul Y).add (X.fun_mul Y)).sub Z using 1
  · rfl
  unfold d₁
  simp only [show 1-x*x=(1-x)*(1+x) by ring,log_mul a.ne' (show 1+x ≠ 0 by positivity),
    log_mul h.ne' h.ne',binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  ring

lemma next_steps : Step d₁ d₂ ∧ Step d₂ d₃ ∧ Step d₃ d₄ ∧ Step d₄ inner := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro x hx <;> have h := hx.1 <;> have a := sub_pos.mpr hx.2 <;>
    have b : 0 < 1+x := by positivity
  all_goals
    have X := hasDerivAt_id' x
    have T := X.const_add 1
    have A := X.const_sub 1
    have C (c : ℝ) := hasDerivAt_const (x := x) (c := c)
  · convert ((X.fun_mul (T.log b.ne')).add (A.fun_mul (A.log a.ne'))).const_mul (-2) using 1
    · rfl
    unfold d₂; field_simp; ring
  · convert ((((C 1).div T b.ne').sub (T.log b.ne')).add (A.log a.ne')).const_mul 2 using 1
    · rfl
    unfold d₃; field_simp; ring
  · convert ((((C (-2)).div (T.fun_pow 2) (pow_ne_zero _ b.ne')).sub
      ((C 2).div T b.ne')).sub ((C 2).div A a.ne')) using 1
    · rfl
    unfold d₄; norm_num; field_simp; ring
  · convert ((((C 4).div (T.fun_pow 3) (pow_ne_zero _ b.ne')).add
      ((C 2).div (T.fun_pow 2) (pow_ne_zero _ b.ne'))).sub
      ((C 2).div (A.fun_pow 2) (pow_ne_zero _ a.ne'))) using 1
    · rfl
    unfold inner; norm_num; field_simp; ring

lemma g_steps (k : ℝ) : Step (g k) (p k) ∧ Step (p k) (q k) ∧
    Step (q k) (r k) ∧ Step (r k) (fun _ => s k) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro x _ <;> have X := hasDerivAt_id' x
  · convert (X.fun_pow 2).fun_mul ((((X.const_sub 1).fun_pow 2).const_mul k).const_add 1) using 1
    · rfl
    unfold p; ring
  · convert (X.const_mul 2).fun_mul
      ((((X.const_sub 1).const_mul k).fun_mul ((X.const_mul 2).const_sub 1)).const_add 1) using 1
    · rfl
    unfold q; ring
  · convert (((((X.const_mul 6).const_sub 1).add
      ((X.fun_pow 2).const_mul 6)).const_mul k).const_add 1).const_mul 2 using 1
    · rfl
    unfold r; ring
  · convert (((X.const_mul 2).sub_const 1).const_mul (12*k)) using 1
    · rfl
    unfold s; ring

def b₁ (z : ℝ) := log (1-z)-log z
def b₂ (z : ℝ) := -(1/z+1/(1-z))
def b₃ (z : ℝ) := 1/z^2-1/(1-z)^2
def b₄ (z : ℝ) := -2*(1/z^3+1/(1-z)^3)
def b₅ (z : ℝ) := 6*(1/z^4-1/(1-z)^4)

lemma entropy_steps : Step binEntropy b₁ ∧ Step b₁ b₂ ∧ Step b₂ b₃ ∧
    Step b₃ b₄ ∧ Step b₄ b₅ := by
  refine ⟨fun _ hx => hasDerivAt_binEntropy hx.1.ne' hx.2.ne,?_,?_,?_,?_⟩ <;>
    intro x hx <;> have h := hx.1 <;> have a := sub_pos.mpr hx.2
  all_goals
    have X := hasDerivAt_id' x
    have A := X.const_sub 1
    have C := hasDerivAt_const (x := x) (c := (1:ℝ))
  · convert (A.log a.ne').sub (X.log h.ne') using 1
    · rfl
    unfold b₂; ring
  · convert ((C.div X h.ne').add (C.div A a.ne')).neg using 1
    · rfl
    unfold b₃; ring
  · convert (C.div (X.fun_pow 2) (pow_ne_zero _ h.ne')).sub
      (C.div (A.fun_pow 2) (pow_ne_zero _ a.ne')) using 1
    · rfl
    unfold b₄; norm_num; field_simp; ring
  · convert ((C.div (X.fun_pow 3) (pow_ne_zero _ h.ne')).add
      (C.div (A.fun_pow 3) (pow_ne_zero _ a.ne'))).const_mul (-2) using 1
    · rfl
    unfold b₅; norm_num; field_simp; ring


def H (k x : ℝ) := binEntropy (g k x)
def h₁ (k x : ℝ) := b₁ (g k x)*p k x
def h₂ (k x : ℝ) := b₁ (g k x)*q k x + b₂ (g k x)*(p k x)^2
def h₃ (k x : ℝ) := b₁ (g k x)*r k x + 3*b₂ (g k x)*p k x*q k x +
  b₃ (g k x)*(p k x)^3
def h₄ (k x : ℝ) := b₁ (g k x)*s k + b₂ (g k x)*(4*p k x*r k x+3*(q k x)^2) +
  6*b₃ (g k x)*(p k x)^2*q k x + b₄ (g k x)*(p k x)^4

lemma chain {k : ℝ} (hk : k ∈ Ico (0:ℝ) (1/2)) :
    Step (H k) (h₁ k) ∧ Step (h₁ k) (h₂ k) ∧ Step (h₂ k) (h₃ k) ∧
    Step (h₃ k) (h₄ k) ∧ Step (h₄ k)
      (fun x => outer (g k x) (1-g k x) (p k x) (q k x) (r k x) (s k)) := by
  obtain ⟨f,f₁,f₂,f₃,f₄⟩ := entropy_steps
  obtain ⟨a,b,c,d⟩ := g_steps k
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro x hx <;> have h := g_interior hk hx
  · exact (f _ h).comp x (a x hx)
  all_goals
    have P := b x hx
    have Q := c x hx
    have R := d x hx
    have B := (f₁ _ h).comp x (a x hx)
    have C := (f₂ _ h).comp x (a x hx)
    have D := (f₃ _ h).comp x (a x hx)
    have E := (f₄ _ h).comp x (a x hx)
  · convert B.fun_mul P using 1
    · rfl
    unfold h₂; simp only [Function.comp_apply]; ring
  · convert (B.fun_mul Q).add (C.fun_mul (P.fun_pow 2)) using 1
    · rfl
    unfold h₃; simp only [Function.comp_apply]; ring
  · convert ((B.fun_mul R).add (((C.const_mul 3).fun_mul P).fun_mul Q)).add
      (D.fun_mul (P.fun_pow 3)) using 1
    · rfl
    unfold h₄; simp only [Function.comp_apply]; ring
  · convert (((B.mul_const (s k)).add (C.fun_mul
      (((P.const_mul 4).fun_mul R).fun_add ((Q.fun_pow 2).const_mul 3)))).add
      (((D.const_mul 6).fun_mul (P.fun_pow 2)).fun_mul Q)).add
      (E.fun_mul (P.fun_pow 4)) using 1
    · rfl
    simp only [Function.comp_apply,b₂,b₃,b₄,b₅,outer]
    ring

lemma first_cont {k : ℝ} (hk : k ∈ Ico (0:ℝ) (1/2)) :
    ContinuousOn (h₁ k) (Ico 0 1) := by
  have rewrite : h₁ k = fun x =>
      2*(1+k*(1-x)*(1-2*x)) *
      (x*log (1-g k x)-2*(x*log x)-x*log (1+k*(1-x)^2)) := by
    funext x
    by_cases a : x = 0
    · simp [h₁,p,a]
    have hk' := hk.1
    have rew : log (g k x)=2*log x+log (1+k*(1-x)^2) := by
      unfold g
      rw [log_mul (pow_ne_zero _ a) (by positivity),log_pow]
      norm_num
    unfold h₁ b₁ p
    rw [rew]
    ring
  rw [rewrite]
  have cg : Continuous (g k) := by unfold g; fun_prop
  have nn : ∀ x ∈ Ico (0:ℝ) 1, 1-g k x ≠ 0 := by
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · simp [← h,g]
    exact (sub_pos.mpr (g_interior hk ⟨h,hx.2⟩).2).ne'
  have hh := hk.1
  have C : ContinuousOn (fun x => log (1-g k x)) (Ico 0 1) :=
    (continuous_const.sub cg).continuousOn.log nn
  have D : Continuous (fun x : ℝ => log (1+k*(1-x)^2)) := by
    apply Continuous.log (by fun_prop)
    intro x
    positivity
  have E := continuous_mul_log
  exact ContinuousOn.mul (by fun_prop) (ContinuousOn.sub (ContinuousOn.sub
    (continuous_id.continuousOn.mul C) (continuous_const.continuousOn.mul E.continuousOn))
    (continuous_id.continuousOn.mul D.continuousOn))

end Frankl.SignalChain
