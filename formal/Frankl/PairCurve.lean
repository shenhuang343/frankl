module

public import Frankl.PairSign
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The gain from revealing a pair

Write the gain beyond twice the one-coordinate term as the difference
of two mutual informations. We prove the tangent comparison at a
single upper endpoint. The sampling argument that supplies these
entropies is not part of this file.
-/

@[expose] public section
noncomputable section
namespace Frankl.PairCurve
open Real

def α : ℝ := 809/500

/-- The parameter d is each off-diagonal probability. -/
def info (p d : ℝ) : ℝ := (p-d)*log (p-d)+(1-p-d)*log (1-p-d)+
  2*(d*log d)-2*(p*log p)-2*((1-p)*log (1-p))

def oddsLog (p d : ℝ) := 2*log d-log (p-d)-log (1-p-d)

def out (p d : ℝ) := 2*(1-p)*d-d^2

def gain (p d : ℝ) := α*(1-p)*info p d - info ((1-p)^2) (out p d)

def slope (p d : ℝ) :=
  α*(1-p)*oddsLog p d - 2*(1-p-d)*oddsLog ((1-p)^2) (out p d)

structure Interior (p d : ℝ) : Prop where
  low : 3/10 ≤ p
  high : p ≤ 46/100
  start : p*(1-p) ≤ d
  last : d < p

variable {p d : ℝ}

lemma pt (h : Interior p d) : 0 < p ∧ p < 1/2 ∧ 0 < 1-p := by
  obtain ⟨a,b,_,_⟩ := h
  constructor
  · linarith
  constructor <;> linarith

lemma cells (h : Interior p d) : 0 < d ∧ 0 < p-d ∧ 0 < 1-p-d ∧ 0 < out p d ∧
    0 < (1-p)^2-out p d ∧ 0 < 1-(1-p)^2-out p d := by
  obtain ⟨a,b,c⟩ := pt h
  have z : 0 < 1-p-d := by linarith only [h.last,b]
  have x := (mul_pos a c).trans_le h.start
  refine ⟨x,sub_pos.mpr h.last,z,?_,?_,?_⟩
  · unfold out; linarith only [mul_pos x (show 0 < 2*(1-p)-d by linarith)]
  · unfold out; linarith only [sq_pos_of_pos z]
  · have m : (1-p)^2 ≤ (7/10:ℝ)^2 := by
      gcongr
      linarith only [h.low]
    unfold out
    linarith only [m,sq_nonneg (1-p-d)]

lemma out_minus (p d : ℝ) : (1-p)^2-out p d = (1-p-d)^2 := by
  unfold out; ring

lemma out_other (p d : ℝ) :
    1-(1-p)^2-out p d = 1-2*(1-p)^2+(1-p-d)^2 := by
  unfold out; ring

lemma independent (hp : 0 < p) (hu : p < 1) : info p (p*(1-p)) = 0 := by
  have v := sub_pos.mpr hu
  unfold info
  rw [show p-p*(1-p) = p^2 by ring, show 1-p-p*(1-p) = (1-p)^2 by ring,
    log_pow,log_pow,log_mul hp.ne' v.ne']
  norm_num
  ring

lemma zero (hp : 0 < p) (hu : p < 1) : gain p (p*(1-p)) = 0 := by
  unfold gain
  have v := sub_pos.mpr hu
  rw [show out p (p*(1-p)) = (1-p)^2*(1-(1-p)^2) by unfold out; ring,
      independent hp hu,independent (by positivity) (by nlinarith : (1-p)^2 < 1)]
  ring

lemma log_ratio (hd : 0 < d) (hp : 0 < p-d) (hq : 0 < 1-p-d) :
    oddsLog p d = log (d^2/((p-d)*(1-p-d))) := by
  unfold oddsLog
  rw [log_div (by positivity) (by positivity),log_pow,log_mul hp.ne' hq.ne']
  push_cast
  ring

lemma ratio_in (h : Interior p d) : 1 ≤ d^2/((p-d)*(1-p-d)) := by
  obtain ⟨_,a,b,_⟩ := cells h
  rw [le_div_iff₀ (mul_pos a b)]
  linarith only [h.start]

lemma ratio_out (h : Interior p d) :
    1 ≤ (out p d)^2/(((1-p)^2-out p d)*(1-(1-p)^2-out p d)) := by
  obtain ⟨_,_,b,_,e,f⟩ := cells h
  have l : 0 ≤ (1-p)^2 - (1-p-d) := by linarith only [h.start]
  have v := mul_nonneg l (show 0 ≤ (1-p)^2+(1-p-d) by positivity)
  rw [le_div_iff₀ (mul_pos e f)]
  unfold out; linarith only [v]

lemma ratio_order (h : Interior p d) :
    (out p d)^2/(((1-p)^2-out p d)*(1-(1-p)^2-out p d)) ≤
      d^2/((p-d)*(1-p-d)) := by
  obtain ⟨a,b,c,_,e,f⟩ := cells h
  rw [div_le_div_iff₀ (mul_pos e f) (mul_pos b c)]
  have ht := PairSign.odds (pt h).2.1.le h.start h.last.le
  unfold out
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg d) c.le)]

theorem log_order (h : Interior p d) :
    0 ≤ oddsLog ((1-p)^2) (out p d) ∧ oddsLog ((1-p)^2) (out p d) ≤ oddsLog p d := by
  obtain ⟨a,b,c,u,v,w⟩ := cells h
  rw [log_ratio a b c, log_ratio u v w]
  exact ⟨log_nonneg (ratio_out h), log_le_log (lt_of_lt_of_le zero_lt_one (ratio_out h))
    (ratio_order h)⟩

theorem info_cont (p : ℝ) : Continuous (info p) := by
  unfold info
  exact (((continuous_mul_log.comp (continuous_const.sub continuous_id')).add
    (continuous_mul_log.comp ((continuous_const.sub continuous_const).sub continuous_id'))).add
    (continuous_const.mul continuous_mul_log) |>.sub continuous_const).sub continuous_const

lemma gain_cont (p : ℝ) : Continuous (gain p) := by
  have ho : Continuous (out p) := by unfold out; fun_prop
  exact (continuous_const.mul (info_cont p)).sub ((info_cont _).comp ho)

lemma info_deriv (hd : 0 < d) (hp : 0 < p-d) (hv : 0 < 1-p-d) :
    HasDerivAt (info p) (oddsLog p d) d := by
  have i := hasDerivAt_id' d
  have a := (hasDerivAt_mul_log hp.ne').comp d (i.const_sub p)
  have b := (hasDerivAt_mul_log hv.ne').comp d (i.const_sub (1-p))
  have c := (hasDerivAt_mul_log hd.ne').const_mul 2
  convert ((((a.add b).add c).sub_const (2*(p*log p))).sub_const (2*((1-p)*log (1-p)))) using 1
  · rfl
  · unfold oddsLog; ring

lemma gain_deriv (h : Interior p d) : HasDerivAt (gain p) (slope p d) d := by
  obtain ⟨a,b,c,u,v,w⟩ := cells h
  have i := hasDerivAt_id' d
  have hd : HasDerivAt (out p) (2*(1-p-d)) d := by
    convert (i.const_mul (2*(1-p))).sub (i.pow 2) using 1
    · rfl
    · norm_num; ring
  convert ((info_deriv a b c).const_mul (α*(1-p))).sub
    ((info_deriv u v w).comp d hd) using 1
  · rfl
  · unfold slope; ring

lemma odds_deriv {f g : ℝ → ℝ} {x a b : ℝ} (h₁ : HasDerivAt f a x)
    (h₂ : HasDerivAt g b x) (hd : 0 < g x) (hp : 0 < f x - g x) (hv : 0 < 1-f x-g x) :
    HasDerivAt (fun y => oddsLog (f y) (g y))
      (2*(b/g x) - (a-b)/(f x-g x) - (-a-b)/(1-f x-g x)) x := by
  exact (((h₂.log hd.ne').const_mul 2).fun_sub
    ((h₁.fun_sub h₂).log hp.ne')).fun_sub (((h₁.const_sub 1).fun_sub h₂).log hv.ne')

def mixed (p d : ℝ) :=
  let v := 1-p
  let z := v-d
  let b := 1-2*v^2+z^2
  2*oddsLog (v^2) (out p d)-α*oddsLog p d +
    (-4+4*z*(2*v-z)/b+8*z/(2*v-d)) - α*v*(1-2*p)/((p-d)*z)

def curve (p d : ℝ) :=
  let v := 1-p
  let z := v-d
  let b := 1-2*v^2+z^2
  α*v*(2/d+1/z+1/(p-d))+2*oddsLog (v^2) (out p d)
    -(4+8*z^2/(out p d)+4*z^2/b)

set_option maxHeartbeats 800000 in
lemma mixed_deriv (h : Interior p d) :
    HasDerivAt (fun x => slope x d) (mixed p d) p := by
  obtain ⟨a,b,c,u,v,w⟩ := cells h
  have hi := hasDerivAt_id' p
  have hv := hi.const_sub 1
  have ho : HasDerivAt (fun x => out x d) (-2*d) p := by
    convert ((hv.const_mul 2).mul_const d).sub_const (d^2) using 1
    · rfl
    ring
  have cp := odds_deriv hi (hasDerivAt_const p d) a b c
  have cq := odds_deriv (hv.pow 2) ho u v w
  have cp' := (hv.const_mul α).fun_mul cp
  have cq' := ((hv.sub_const d).const_mul 2).fun_mul cq
  have ht : 0 < 2*(1-p)-d := by linarith only [c,a]
  convert cp'.fun_sub cq' using 1
  · rfl
  unfold mixed
  simp only [Pi.pow_apply]
  rw [out_minus,out_other]
  rw [out_other] at w
  rw [show out p d = d*(2*(1-p)-d) by unfold out; ring]
  norm_num
  field_simp
  ring

set_option maxHeartbeats 600000 in
lemma curve_deriv (h : Interior p d) :
    HasDerivAt (slope p) (curve p d) d := by
  obtain ⟨a,b,c,u,v,w⟩ := cells h
  have hi := hasDerivAt_id' d
  have ho : HasDerivAt (out p) (2*(1-p-d)) d := by
    convert (hi.const_mul (2*(1-p))).sub (hi.pow 2) using 1
    · rfl
    · norm_num; ring
  have cp := odds_deriv (hasDerivAt_const d p) hi a b c
  have cq := odds_deriv (hasDerivAt_const d ((1-p)^2)) ho u v w
  have cp' := cp.const_mul (α*(1-p))
  have cq' := ((hi.const_sub (1-p)).const_mul 2).fun_mul cq
  convert cp'.fun_sub cq' using 1
  · rfl
  unfold curve
  rw [out_minus,out_other]
  rw [out_other] at w
  field_simp
  ring

/-- A convenient mean value principle, allowing loss of differentiability
at either of the two endpoints. -/
lemma rising {f g : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x)
    (hn : ∀ x ∈ Set.Ioo a b, 0 ≤ g x) : f a ≤ f b := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  obtain ⟨c,bounds,eq⟩ := exists_hasDerivAt_eq_slope f g e hc hd
  have h₁ := hn c bounds
  rw [eq, le_div_iff₀ (sub_pos.mpr e), zero_mul] at h₁
  exact sub_nonneg.mp h₁

lemma log_area {x : ℝ} (hx : 1 ≤ x) : 2*log x ≤ x-1/x := by
  let f (y : ℝ) := y-1/y-2*log y
  let g (y : ℝ) := (y-1)^2/y^2
  have hd (y : ℝ) (hp : 0 < y) : HasDerivAt f (g y) y := by
    have i := hasDerivAt_id' y
    convert (i.sub ((hasDerivAt_const y 1).div i hp.ne')).sub ((i.log hp.ne').const_mul 2)
      using 1
    unfold g; field_simp; ring
  have h := rising (f := f) (g := g) hx
    (fun y hy => (hd y (lt_of_lt_of_le zero_lt_one hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (zero_lt_one.trans hy.1)) (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold f at h
  rw [log_one,div_one] at h
  linarith

lemma mixed_logs (h : Interior p d) :
    2*oddsLog ((1-p)^2) (out p d)-α*oddsLog p d ≤
      191/1000*((d-p*(1-p))*(d^2+(p-d)*(1-p-d))/(d^2*((p-d)*(1-p-d)))) := by
  obtain ⟨a,b,c,_⟩ := cells h
  let x := d^2/((p-d)*(1-p-d))
  have hx : x-1/x = (d-p*(1-p))*(d^2+(p-d)*(1-p-d))/(d^2*((p-d)*(1-p-d))) := by
    unfold x; field_simp; ring
  have v : 2*oddsLog p d ≤ x - 1/x := by
    rw [log_ratio a b c]
    exact log_area (ratio_in h)
  rw [← hx]
  unfold α
  linarith only [v,(log_order h).2]

set_option maxHeartbeats 800000 in
theorem mixed_sign (h : Interior p d) : mixed p d ≤ 0 := by
  have ht := PairSign.sign_interval h.low h.high h.start h.last.le
  obtain ⟨hd,hm,hz,_,_,hb⟩ := cells h
  rw [out_other] at hb
  have hh : 0 < 2*(1-p)-d := by linarith only [hd,hz]
  unfold mixed
  dsimp only
  have m := mixed_logs h
  refine le_trans (sub_le_sub (add_le_add m (le_refl _)) (le_refl _)) ?_
  have hb' : 0 < 1-(1-p)^2*2+(1-p-d)^2 := by linarith only [hb]
  have hh' : 0 < (1-p)*2-d := by linarith only [hh]
  unfold α
  field_simp
  unfold PairSign.mixed at ht
  dsimp only at ht
  linarith only [ht]

lemma input_four (h : Interior p d) :
    16 ≤ 2/d+1/(1-p-d)+1/(p-d) := by
  have aux {x : ℝ} (hx : 0 < x) : 8-16*x ≤ 1/x := by
    rw [le_div_iff₀ hx]
    linarith only [sq_nonneg (4*x-1)]
  obtain ⟨hd,hp,hv,_⟩ := cells h
  rw [show (2:ℝ)/d = 2*(1/d) by ring]
  linarith only [aux hd,aux hp,aux hv]

lemma output_four {v z : ℝ} (hv : 0 < v) (hu : v ≤ 7/10)
    (hz : 0 < z) (hf : z ≤ v^2) :
    4+8*z^2/(v^2-z^2)+4*z^2/(1-2*v^2+z^2) ≤ 4/(1-v^2)^2 := by
  have a : 0 < 1-v^2 := by nlinarith
  have b : 0 < 1-2*v^2 := by nlinarith
  have h₀ : z^2 ≤ (v^2)^2 := by gcongr
  have c : 0 < v^2-z^2 := by nlinarith [mul_pos (sq_pos_of_pos hv) a]
  have d : 0 < 1-2*v^2+z^2 := by positivity
  have h₁ : 8*z^2/(v^2-z^2) ≤ 8*v^2/(1-v^2) := by
    rw [div_le_div_iff₀ c a]
    linarith only [h₀]
  have h₂ : 4*z^2/(1-2*v^2+z^2) ≤ 4*v^4/(1-v^2)^2 := by
    rw [div_le_div_iff₀ d (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h₀ b.le]
  refine (add_le_add (add_le_add (le_refl _) h₁) h₂).trans_eq ?_
  field_simp; ring

lemma shape {v : ℝ} (hl : 54/100 ≤ v) (hh : v ≤ 7/10) :
    4/(1-v^2)^2 ≤ α*v*16 := by
  have hv : 0 < v := by linarith
  have h : 0 < 1-v^2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  unfold α
  rcases le_total v (6/10) with a|a
  · have b : (64/100:ℝ)^2 ≤ (1-v^2)^2 := by gcongr; nlinarith
    linarith only [mul_le_mul hl b (by norm_num) hv.le]
  · have b : (51/100:ℝ)^2 ≤ (1-v^2)^2 := by gcongr; nlinarith
    linarith only [mul_le_mul a b (by norm_num) hv.le]

theorem curve_sign (h : Interior p d) : 0 ≤ curve p d := by
  have hv : 0 < 1-p := (pt h).2.2
  have hl : 54/100 ≤ 1-p := by linarith only [h.high]
  have hh : 1-p ≤ 7/10 := by linarith only [h.low]
  have ha := output_four hv hh (cells h).2.2.1
    (show 1-p-d ≤ (1-p)^2 by linarith only [h.start])
  have he := (ha.trans (shape hl hh)).trans
    (mul_le_mul_of_nonneg_left (input_four h) (show 0 ≤ α*(1-p) by unfold α; positivity))
  unfold curve
  dsimp only
  rw [show (1-p)^2-(1-p-d)^2 = out p d by unfold out; ring] at he
  have hm := (log_order h).1
  linarith only [he,hm]

theorem slope_increasing {e : ℝ} (h : Interior p d) (he : e < p) (ord : d ≤ e) :
    slope p d ≤ slope p e := by
  have his {x : ℝ} (hl : d ≤ x) (hr : x ≤ e) : Interior p x :=
    ⟨h.low,h.high,h.start.trans hl,hr.trans_lt he⟩
  exact rising (g := curve p) ord
    (fun _ hy => (curve_deriv (his hy.1 hy.2)).continuousAt.continuousWithinAt)
    (fun _ hy => curve_deriv (his hy.1.le hy.2.le))
    (fun _ hy => curve_sign (his hy.1.le hy.2.le))

theorem slope_decreasing {q : ℝ} (lo : 3/10 ≤ p) (hi : q ≤ 46/100) (ord : p ≤ q)
    (hl : q*(1-q) ≤ d) (hr : d < p) : slope q d ≤ slope p d := by
  have his {x : ℝ} (l : p ≤ x) (r : x ≤ q) : Interior x d := by
    have hx : x*(1-x) ≤ q*(1-q) := by
      linarith only [mul_nonneg (sub_nonneg.mpr r) (show 0 ≤ 1-q-x by linarith)]
    exact ⟨lo.trans l,r.trans hi,hx.trans hl,hr.trans_le l⟩
  have h := rising (f := fun x => -slope x d) (g := fun x => -mixed x d) ord
    (fun _ hy => (mixed_deriv (his hy.1 hy.2)).neg.continuousAt.continuousWithinAt)
    (fun _ hy => (mixed_deriv (his hy.1.le hy.2.le)).neg)
    (fun _ hy => neg_nonneg.mpr (mixed_sign (his hy.1.le hy.2.le)))
  exact neg_le_neg_iff.mp h

theorem tangent (h : Interior p d) {x : ℝ} (h₀ : p*(1-p) ≤ x) (h₁ : x ≤ p) :
    gain p d + slope p d * (x-d) ≤ gain p x := by
  rcases lt_trichotomy x d with hx|hx|hx
  · obtain ⟨y,⟨hy,hz⟩,eq⟩ := exists_hasDerivAt_eq_slope (gain p) (slope p) hx
      (gain_cont p).continuousOn fun _ e =>
        gain_deriv ⟨h.low,h.high,h₀.trans e.1.le,e.2.trans h.last⟩
    have hn := slope_increasing
      (show Interior p y from ⟨h.low,h.high,h₀.trans hy.le,hz.trans h.last⟩) h.last hz.le
    rw [eq, div_le_iff₀ (sub_pos.mpr hx)] at hn
    linarith only [hn]
  · rw [hx,sub_self,mul_zero,add_zero]
  · obtain ⟨y,⟨hy,hz⟩,eq⟩ := exists_hasDerivAt_eq_slope (gain p) (slope p) hx
      (gain_cont p).continuousOn fun _ e =>
        gain_deriv ⟨h.low,h.high,h.start.trans e.1.le,e.2.trans_le h₁⟩
    have hn := slope_increasing h (hz.trans_le h₁) hy.le
    rw [eq, le_div_iff₀ (sub_pos.mpr hx)] at hn
    linarith only [hn]

lemma slope_zero (hp : 0 < p) (hu : p < 1) : slope p (p*(1-p)) = 0 := by
  have aux {x : ℝ} (a : 0 < x) (b : x < 1) : oddsLog x (x*(1-x)) = 0 := by
    unfold oddsLog
    rw [show x-x*(1-x)=x^2 by ring,show 1-x-x*(1-x)=(1-x)^2 by ring,
      log_mul a.ne' (sub_pos.mpr b).ne',log_pow,log_pow]
    push_cast
    ring
  unfold slope
  rw [show out p (p*(1-p)) = (1-p)^2*(1-(1-p)^2) by unfold out; ring,aux hp hu,
    aux (sq_pos_of_pos (sub_pos.mpr hu)) (by nlinarith)]
  ring

theorem decreasing {q : ℝ} (lo : 3/10 ≤ p) (hi : q ≤ 46/100) (ord : p ≤ q)
    (hl : q*(1-q) ≤ d) (hr : d ≤ p) : gain q d ≤ gain p d := by
  have a : 0 < p := by linarith
  have b : p < 1 := by linarith
  have he : p*(1-p) ≤ q*(1-q) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ord) (show 0 ≤ 1-q-p by linarith)]
  have ht := tangent ⟨lo,ord.trans hi,le_refl _,by nlinarith⟩ he (hl.trans hr)
  rw [slope_zero a b,zero a b,zero_mul,add_zero] at ht
  have hv := rising (f := fun x => gain p x-gain q x) (g := fun x => slope p x-slope q x)
    hl ((gain_cont p).sub (gain_cont q)).continuousOn
    (fun _ h => (gain_deriv ⟨lo,ord.trans hi,he.trans h.1.le,h.2.trans_le hr⟩).fun_sub
      (gain_deriv ⟨lo.trans ord,hi,h.1.le,h.2.trans_le (hr.trans ord)⟩))
    (fun _ h => sub_nonneg.mpr (slope_decreasing lo hi ord h.1.le (h.2.trans_le hr)))
  rw [zero (a.trans_le ord) (by linarith : q < 1)] at hv
  linarith only [ht,hv]

/-- One certified contact at frequency q implies the needed distance
price at every lower frequency in the same band. -/
theorem transfer {p q t D k u G : ℝ}
    (hp : 3/10 ≤ p) (hle : p ≤ q) (hc : Interior q t)
    (hk : 0 ≤ k) (hu : k*(q*(1-q)) ≤ u)
    (left : (k*(q*(1-q))-u)*(q*(1-q)) ≤ gain q t+slope q t*(q*(1-q)-t))
    (right : (k*q-u)*(q*(1-q)) ≤ gain q t+slope q t*(q-t))
    (hd : D ≤ p) (hn : 0 ≤ G) (hprice : gain p D ≤ G) :
    (k*D-u)*(p*(1-p)) ≤ G := by
  have hq := pt hc
  apply Dozen.price_diameter (by linarith : 0 ≤ p) hle hq.2.1.le hk hn hu
  intro he
  have hm := decreasing hp hc.high hle he hd
  have ht := tangent hc he (hd.trans hle)
  have hv : (k*D-u)*(q*(1-q)) ≤ gain q t+slope q t*(D-t) := by
    rcases le_total (k*(q*(1-q))) (slope q t) with h|h
    · linarith only [left,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr he)]
    · linarith only [right,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hd.trans hle))]
  exact hv.trans (ht.trans (hm.trans hprice))

end Frankl.PairCurve
