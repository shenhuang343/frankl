module
public import Frankl.SevenRolle
public import Frankl.SignalChain

/-!
# The diagonal entropy gap and its seventh derivative

Write r = (sqrt 5 - 1)/2. The gap is h(x²) - (1+r) x h(x),
where h is binary entropy in nats.
-/
@[expose] public section
noncomputable section
namespace Frankl.Golden
open Set Real SignalRolle SevenRolle SignalGram SignalChain

def r : ℝ := (√5-1)/2
def δ : ℝ := 1-r

theorem root_rel : r*r = 1-r := by
  unfold r
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem bracket : 0.61803398874989484820458683 ≤ r ∧
    r ≤ 0.61803398874989484820458684 := by
  unfold r
  have g := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have p := Real.sqrt_nonneg (5:ℝ)
  constructor
  · by_contra! bad
    have a : √5 < 2.23606797749978969640917366 := by linarith
    nlinarith [sq_lt_sq' (by linarith : -2.23606797749978969640917366 < √5) a]
  · by_contra! bad
    have a : 2.23606797749978969640917368 < √5 := by linarith
    nlinarith [sq_lt_sq' (by linarith : -√5 < 2.23606797749978969640917368) a]

theorem root_range : r ∈ Ioo (0:ℝ) 1 := by
  constructor <;> linarith [bracket.1,bracket.2]

def F (x : ℝ) := δ*(x*binEntropy x)-SignalChain.diagonal x
def G (x : ℝ) := δ*(binEntropy x+x*b₁ x)-d₁ x
def G₂ (x : ℝ) := δ*(2*b₁ x+x*b₂ x)-d₂ x
def G₃ (x : ℝ) := δ*(3*b₂ x+x*b₃ x)-d₃ x
def G₄ (x : ℝ) := δ*(4*b₃ x+x*b₄ x)-d₄ x
def G₅ (x : ℝ) := -4*δ/x^3 - 6*δ/(1-x)^4 + 4*r/(1-x)^3 + 4/(1+x)^3 + 12/(1+x)^4
def G₆ (x : ℝ) := 12*δ/x^4 - 24*δ/(1-x)^5 + 12*r/(1-x)^4 - 12/(1+x)^4 - 48/(1+x)^5
def G₇ (x : ℝ) := -48*δ/x^5 - 120*δ/(1-x)^6 + 48*r/(1-x)^5 + 48/(1+x)^5 + 240/(1+x)^6

theorem formula (x : ℝ) :
    F x = binEntropy (x*x)-(1+r)*x*binEntropy x := by
  unfold F δ SignalChain.diagonal deficit
  ring

theorem endpoints : F 0=0 ∧ F 1=0 ∧ G 0=0 := by
  simp [formula,G,d₁]

theorem at_root : F r=0 ∧ G r=0 := by
  have a := root_rel
  have b := root_range.1
  have v : (1+r)*r=1 := by linarith only [a]
  have k : log (1-r) = 2*log r := by
    rw [← a, log_mul b.ne' b.ne',two_mul]
  have l : log (1+r) = -log r := by
    have e := log_mul (show 1+r ≠ 0 by positivity) b.ne'
    rw [v,log_one] at e
    linarith
  constructor
  · rw [formula,a,binEntropy_one_sub,v,one_mul,sub_self]
  · unfold G δ d₁ b₁
    simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,k,l]
    linarith only [congrArg (fun z => z*log r) a]

lemma first_five : Step F G ∧ Step G G₂ ∧ Step G₂ G₃ ∧ Step G₃ G₄ ∧ Step G₄ G₅ := by
  obtain ⟨a,b,c,d,e⟩ := entropy_steps
  obtain ⟨i,j,k,l⟩ := next_steps
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro x hx <;> have X := hasDerivAt_id' x
  · convert ((X.fun_mul (a x hx)).const_mul δ).fun_sub (first_step x hx) using 1
    · rfl
    unfold G
    ring
  · convert (((a x hx).fun_add (X.fun_mul (b x hx))).const_mul δ).fun_sub (i x hx) using 1
    · rfl
    unfold G₂
    ring
  · convert ((((b x hx).const_mul 2).fun_add (X.fun_mul (c x hx))).const_mul δ).fun_sub
      (j x hx) using 1
    · rfl
    unfold G₃
    ring
  · convert ((((c x hx).const_mul 3).fun_add (X.fun_mul (d x hx))).const_mul δ).fun_sub
      (k x hx) using 1
    · rfl
    unfold G₄
    ring
  · convert ((((d x hx).const_mul 4).fun_add (X.fun_mul (e x hx))).const_mul δ).fun_sub
      (l x hx) using 1
    · rfl
    have h := hx.1
    have y := sub_pos.mpr hx.2
    have z : 0 < 1+x := by positivity
    unfold G₅ b₄ b₅ SignalFifth.inner δ
    field_simp
    ring

lemma last_two : Step G₅ G₆ ∧ Step G₆ G₇ := by
  constructor <;> intro x hx
  all_goals
    have h := hx.1
    have y := sub_pos.mpr hx.2
    have z : 0 < 1+x := by positivity
    have X := hasDerivAt_id' x
    have A := X.const_sub 1
    have B := X.const_add 1
    have C (u : ℝ) := hasDerivAt_const (x := x) (c := u)
  · convert (((((C (-4*δ)).div (X.fun_pow 3) (by positivity)).sub
      ((C (6*δ)).div (A.fun_pow 4) (pow_ne_zero _ y.ne'))).add
      ((C (4*r)).div (A.fun_pow 3) (pow_ne_zero _ y.ne'))).add
      ((C 4).div (B.fun_pow 3) (pow_ne_zero _ z.ne'))).add
      ((C 12).div (B.fun_pow 4) (pow_ne_zero _ z.ne')) using 1
    · rfl
    unfold G₆
    norm_num
    field_simp
    ring
  · convert (((((C (12*δ)).div (X.fun_pow 4) (by positivity)).sub
      ((C (24*δ)).div (A.fun_pow 5) (pow_ne_zero _ y.ne'))).add
      ((C (12*r)).div (A.fun_pow 4) (pow_ne_zero _ y.ne'))).sub
      ((C 12).div (B.fun_pow 4) (pow_ne_zero _ z.ne'))).sub
      ((C 48).div (B.fun_pow 5) (pow_ne_zero _ z.ne')) using 1
    · rfl
    unfold G₇
    norm_num
    field_simp
    ring

theorem sign {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : G₇ x < 0 := by
  have a := hx.1
  have b := sub_pos.mpr hx.2
  have c : 0 < 1+x := by positivity
  have p := root_range.1
  have u : 1/3 < δ := by unfold δ; linarith [bracket.2]
  have h : 48*r/(1-x)^5 < 120*δ/(1-x)^6 := by
    field_simp
    nlinarith [bracket.2]
  have k : 240/(1+x)^6 ≤ 240/(1+x)^5 := by
    field_simp
    linarith
  have j : 288/(1+x)^5 < 48*δ/x^5 := by
    have t := pow_le_pow_left₀ (show 0 ≤ 2*x by positivity)
      (show 2*x ≤ 1+x by linarith [hx.2]) 5
    field_simp
    nlinarith only [mul_lt_mul_of_pos_right u (pow_pos c 5),t,pow_pos a 5]
  unfold G₇
  rw [neg_mul,neg_div]
  have combine : 48/(1+x)^5 + 240/(1+x)^5 = 288/(1+x)^5 := by ring
  linarith only [h,k,j,combine]

lemma continuous_G : ContinuousAt G 0 := by
  have a : ContinuousAt (fun x : ℝ => x*log (1+x)) 0 := by fun_prop (disch := norm_num)
  have b : Continuous (fun x : ℝ => (1-x)*log (1-x)) :=
    continuous_mul_log.comp (continuous_const.sub continuous_id)
  have c : ContinuousAt (fun x : ℝ => x*log (1-x)) 0 := by fun_prop (disch := norm_num)
  have e : (fun x => x*b₁ x) = (fun x : ℝ => x*log (1-x))-(fun x : ℝ => x*log x) := by
    ext x; simp only [Pi.sub_apply,b₁]; ring
  have k : ContinuousAt (fun x => x*b₁ x) 0 := by
    rw [e]
    exact c.sub continuous_mul_log.continuousAt
  have t : ContinuousAt d₁ 0 := continuousAt_const.mul (a.add b.continuousAt)
  have h : ContinuousAt binEntropy 0 := by fun_prop
  exact (continuousAt_const.mul (h.add k)).sub t

def curve : Jet :=
  ⟨F,G,G₂,G₃,G₄,G₅,G₆,G₇,
   first_five.1,first_five.2.1,first_five.2.2.1,first_five.2.2.2.1,first_five.2.2.2.2,
   last_two.1,last_two.2,by unfold F SignalChain.diagonal deficit; fun_prop,
   continuous_G.continuousWithinAt⟩

theorem bound {t A B : ℝ} (ht : 0 < t) (tu : t < r)
    (h : F t=mass r t*(A+B*t)) (k : G t=mass₁ r t*(A+B*t)+mass r t*B)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : mass r x*(A+B*x) ≤ F x :=
  support_line curve endpoints.1 endpoints.2.1 endpoints.2.2 ht tu root_range.2
    at_root.1 at_root.2 (fun _ he => sign he) h k hx

end Frankl.Golden
