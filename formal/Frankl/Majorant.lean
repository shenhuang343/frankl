module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Frankl.Information

/-!
# Exponential majorant for a truncated quadratic

The proof uses a mean-value argument on each side of zero and a
second contact at one. The cubic is allowed to have degree below three.
-/

@[expose] public section
noncomputable section
namespace Frankl.Majorant
open Real

def ratio (u v r t x : ℝ) : ℝ := u/x - v - r*(1+x) + t/(1-x)

lemma decreasing {u v r t x y : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) (ht : t ≤ 0)
    (hp : 0 < x*y) (h : x < y) (h' : y < 1 ∨ t = 0) :
    ratio u v r t y ≤ ratio u v r t x := by
  have hx : x ≠ 0 := left_ne_zero_of_mul hp.ne'
  have hy : y ≠ 0 := right_ne_zero_of_mul hp.ne'
  have h₁ : u/y ≤ u/x := by
    apply sub_nonneg.mp
    rw [div_sub_div _ _ hx hy]
    exact div_nonneg (by linarith only [mul_le_mul_of_nonneg_left h.le hu]) hp.le
  have h₂ : t/(1-y) ≤ t/(1-x) := by
    rcases h' with hy'|he
    · rw [div_le_div_iff₀ (by linarith : 0 < 1-y) (by linarith : 0 < 1-x)]
      linarith only [mul_le_mul_of_nonpos_left h.le ht]
    simp [he]
  unfold ratio
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h.le hr]

lemma factor_floor {a b u v r t : ℝ} {F G : ℝ → ℝ}
    (hu : 0 ≤ u) (hr : 0 ≤ r) (ht : t ≤ 0)
    (hd : ∀ x, HasDerivAt F (G x) x)
    (hf : ∀ x, x ≠ 0 → x ≠ 1 → x < 1 → ∃ z > 0, G x = z * ratio u v r t x)
    (ha : 1 ≤ F a) (hb : 1 ≤ F b) (h : b ≤ 0 ∨ (0 ≤ a ∧ b ≤ 1))
    {x : ℝ} (hl : a ≤ x) (hh : x ≤ b) : 1 ≤ F x := by
  by_contra! hm
  have hax : a < x := hl.lt_of_ne (by rintro rfl; linarith)
  have hxb : x < b := hh.lt_of_ne (by rintro rfl; linarith)
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  obtain ⟨i,⟨ia,ix⟩,hi⟩ := exists_hasDerivAt_eq_slope F G hax
    cont.continuousOn (fun y _ => hd y)
  obtain ⟨j,⟨jx,jb⟩,hj⟩ := exists_hasDerivAt_eq_slope F G hxb
    cont.continuousOn (fun y _ => hd y)
  have hij : i < j := ix.trans jx
  have hj' : j < 1 := by rcases h with h|h <;> linarith
  have hmul : 0 < i*j := by
    rcases h with h|h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_pos (by linarith) (by linarith)
  obtain ⟨s,hs,es⟩ := hf i (left_ne_zero_of_mul hmul.ne') (hij.trans hj').ne (hij.trans hj')
  obtain ⟨q,hq,eq⟩ := hf j (right_ne_zero_of_mul hmul.ne') hj'.ne hj'
  have hI : ratio u v r t i < 0 := by
    apply neg_of_mul_neg_right _ hs.le
    rw [← es,hi]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hJ : 0 < ratio u v r t j := by
    apply pos_of_mul_pos_right _ hq.le
    rw [← eq,hj]
    exact div_pos (by linarith) (by linarith)
  linarith only [hI,hJ,decreasing (v:=v) hu hr ht hmul hij (.inl hj')]

def R (a b e x : ℝ) : ℝ := 1+a*x+b*x^2+e*x^3
def g (a k x : ℝ) : ℝ := a*x-k*x^2
def F (a b e k x : ℝ) : ℝ := R a b e x * exp (-g a k x)
def G (a b e k x : ℝ) : ℝ :=
  (a+2*b*x+3*e*x^2-(a-2*k*x)*R a b e x) * exp (-g a k x)

lemma slope (a b e k x : ℝ) : HasDerivAt (F a b e k) (G a b e k x) x := by
  have hi := hasDerivAt_id' x
  have h2 := hi.mul hi
  have h3 := h2.mul hi
  have hp : HasDerivAt (R a b e) (a+2*b*x+3*e*x^2) x := by
    convert ((((hi.const_mul a).const_add 1).add (h2.const_mul b)).add
      (h3.const_mul e)) using 1
    · ext y; simp [R,pow_succ]
    · simp only [Pi.mul_apply]; ring
  have hq : HasDerivAt (g a k) (a-2*k*x) x := by
    convert (hi.const_mul a).sub (h2.const_mul k) using 1
    · ext y; simp [g,sq]
    · ring
  convert hp.mul hq.neg.exp using 1
  · rfl
  · simp only [G,Pi.neg_apply]; ring

def U (a b k : ℝ) : ℝ := 2*b-a^2+2*k
def V (a b e k : ℝ) : ℝ := 2*k*b-a*e
def T (a b e k : ℝ) : ℝ := a+2*b+3*e-(a-2*k)*(1+a+b+e)

lemma split (a b e k : ℝ) {x : ℝ} (hx : x ≠ 0) (h : x ≠ 1) :
    G a b e k x = (x^2*(1-x)*exp (-g a k x)) *
      ratio (U a b k) (V a b e k) (2*e*k) (T a b e k) x := by
  have hn : 1-x ≠ 0 := sub_ne_zero.mpr h.symm
  unfold G R ratio U V T
  field_simp
  ring


lemma left_factor (a b e k : ℝ) (x : ℝ) (hx : x ≠ 0) (h : x ≠ 1) (hn : x < 1) :
    ∃ z > 0, G a b e k x =
      z * ratio (U a b k) (V a b e k) (2*e*k) (T a b e k) x :=
  ⟨_,mul_pos (mul_pos (sq_pos_of_ne_zero hx) (sub_pos.mpr hn)) (exp_pos _),
    split a b e k hx h⟩

lemma one_left (a b e k : ℝ) : F a b e k 0 = 1 := by simp [F,g,R]

lemma one_right {a b e k : ℝ} (h : 1+a+b+e = exp (a-k)) : F a b e k 1 = 1 := by
  simp only [F,R,g,mul_one,one_pow,h,exp_neg]
  exact mul_inv_cancel₀ (exp_pos _).ne'

lemma after_one {a b e k : ℝ} (hu : 0 ≤ U a b k) (hr : 0 ≤ 2*e*k)
    (ht : T a b e k = 0) (h1 : F a b e k 1 = 1) {x : ℝ} (hx : 1 < x) :
    1 ≤ F a b e k x := by
  have cont : Continuous (F a b e k) := continuous_iff_continuousAt.mpr
    fun y => (slope a b e k y).continuousAt
  obtain ⟨c,⟨hc,cc⟩,hz⟩ := exists_hasDerivAt_eq_zero (f' := G a b e k)
    (zero_lt_one' ℝ) cont.continuousOn ((one_left a b e k).trans h1.symm)
    (fun y _ => slope a b e k y)
  obtain ⟨r,hrp,he⟩ := left_factor a b e k c hc.ne' cc.ne cc
  rw [he] at hz
  have eq := (mul_eq_zero.mp hz).resolve_left hrp.ne'
  obtain ⟨i,⟨hi,ix⟩,hs⟩ := exists_hasDerivAt_eq_slope _ _ hx
    cont.continuousOn (fun y _ => slope a b e k y)
  have hi' := zero_lt_one.trans hi
  have hlow := (decreasing (v:=V a b e k) hu hr ht.le (mul_pos hc hi')
    (cc.trans hi) (.inr ht)).trans eq.le
  have hneg : 0 ≤ G a b e k i := by
    rw [split a b e k hi'.ne' hi.ne']
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hi.le)) (exp_pos _).le)
      hlow
  rw [hs,h1] at hneg
  exact sub_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr hx)).mp hneg)

lemma before_zero {a b e k : ℝ} (hu : 0 ≤ U a b k) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (ht : T a b e k ≤ 0) (he : e = 0) {x : ℝ} (hx : x < 0) :
    1 ≤ F a b e k x := by
  have cont : Continuous (F a b e k) := continuous_iff_continuousAt.mpr
    fun y => (slope a b e k y).continuousAt
  obtain ⟨i,⟨ix,hi⟩,hs⟩ := exists_hasDerivAt_eq_slope _ _ hx
    cont.continuousOn (fun y _ => slope a b e k y)
  obtain ⟨r,hrp,hq⟩ := left_factor a b e k i hi.ne (hi.trans zero_lt_one).ne
    (hi.trans zero_lt_one)
  have hlow : G a b e k i ≤ 0 := by
    rw [hq]
    apply mul_nonpos_of_nonneg_of_nonpos hrp.le
    unfold ratio
    have hn := div_nonpos_of_nonneg_of_nonpos hu hi.le
    have hp := div_nonpos_of_nonpos_of_nonneg ht (by linarith : 0 ≤ 1-i)
    have hV : 0 ≤ V a b e k := by unfold V; rw [he,mul_zero,sub_zero]; positivity
    rw [he] at hp ⊢
    simp only [mul_zero,zero_mul,sub_zero]
    rw [he] at hV
    linarith only [hn,hV,hp]
  rw [hs,one_left,div_nonpos_iff] at hlow
  rcases hlow with h|h <;> linarith

lemma comparison {a b e k R₀ x : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hu : 0 ≤ U a b k) (ht : T a b e k ≤ 0)
    (h : 1+a+b+e = exp (a-k)) (hend : e = 0 ∨ 1 ≤ F a b e k R₀)
    (hx : R₀ ≤ x) (hh : x ≤ 1 ∨ T a b e k = 0) :
    exp (g a k x) ≤ R a b e x := by
  have h1 := one_right h
  have he0 : 0 ≤ 2*e*k := by positivity
  have minf : 1 ≤ F a b e k x := by
    rcases lt_or_ge x 0 with hx₁|hx₁
    · rcases hend with h0|h0
      · exact before_zero hu hk hb ht h0 hx₁
      exact factor_floor hu he0 ht (slope a b e k) (left_factor a b e k)
        h0 (one_left a b e k).ge (.inl le_rfl) hx hx₁.le
    rcases lt_or_ge 1 x with hx₂|hx₂
    · exact after_one hu he0 (hh.resolve_left (not_le.mpr hx₂)) h1 hx₂
    exact factor_floor hu he0 ht (slope a b e k) (left_factor a b e k)
      (one_left a b e k).ge h1.ge (.inr ⟨le_rfl,le_rfl⟩) hx₁ hx₂
  rw [F,exp_neg,← div_eq_mul_inv] at minf
  simpa using (le_div_iff₀ (exp_pos _)).mp minf


lemma increasing {a b e x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hy : 0 ≤ y) (h : y ≤ x) : R a b e y ≤ R a b e x := by
  have h2 := pow_le_pow_left₀ hy h 2
  have h3 := pow_le_pow_left₀ hy h 3
  unfold R
  gcongr

/-- Score at min(x, cap), with cap chosen to be the vertex if it is
relevant. The estimate actually holds for every cap at least one.
The last hypothesis restricts the tests with no exact second contact. -/
theorem clipped_exponential {L A k e r x cap : ℝ}
    (hA : A = exp L) (hk : 0 ≤ k) (hl : k ≤ L) (he : 0 ≤ e)
    (hr : 1 ≤ r) (hx : -r ≤ x) (hc : 1 ≤ cap)
    (hb : 0 ≤ A-1-L-k-e)
    (hu : (L+k)^2 ≤ 2*(A-1-L-e))
    (ht : e+(A-1)*k ≤ (A+1)*L-2*(A-1))
    (hend : e = 0 ∨ 1/A ≤ R (L+k) (A-1-L-k-e) e (-r))
    (hh : x ≤ 1 ∨ e+(A-1)*k = (A+1)*L-2*(A-1)) :
    exp (g (L+k) k (min x cap)) ≤ R (L+k) (A-1-L-k-e) e x := by
  let a := L+k
  let b := A-1-L-k-e
  have ha : 0 ≤ a := by unfold a; linarith
  have eq : 1+a+b+e = exp (a-k) := by
    unfold a b
    rw [add_sub_cancel_right,← hA]
    ring
  have u : 0 ≤ U a b k := by unfold U a b; linarith
  have t : T a b e k ≤ 0 := by unfold T a b; linarith only [ht]
  have endp : e = 0 ∨ 1 ≤ F a b e k (-r) := by
    rcases hend with h|h
    · exact .inl h
    right
    rw [F,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul]
    apply le_trans _ h
    rw [hA,one_div,← exp_neg,exp_le_exp]
    have h1 : a ≤ a*r := le_mul_of_one_le_right ha hr
    unfold g
    unfold a at h1 ⊢
    linarith only [h1,hk,mul_nonneg hk (sq_nonneg (-r))]
  have hmin : min x cap ≤ 1 ∨ T a b e k = 0 := by
    rcases hh with h|h
    · exact .inl ((min_le_left ..).trans h)
    right
    unfold T a b
    linarith only [h]
  have h0 : -r ≤ min x cap := le_min hx (by linarith)
  refine le_trans (comparison hb he hk u t eq endp h0 hmin) ?_
  rcases le_total x cap with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  exact increasing ha hb he (by linarith) h

end Frankl.Majorant
