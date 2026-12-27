module
public import Frankl.SignalSign
public import Frankl.SignalGram

/-!
# Pull the sign back to the open square

The functions p,q,r,s are the first four derivatives of g. Entropy
and the diagonal of the Gram kernel are in natural units.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalFifth
open Real Set SignalSign

def g (k x : ℝ) := x^2*(1+k*(1-x)^2)
def p (k x : ℝ) := 2*x*(1+k*(1-x)*(1-2*x))
def q (k x : ℝ) := 2*(1+k*(1-6*x+6*x^2))
def r (k x : ℝ) := 12*k*(2*x-1)
def s (k : ℝ) := 24*k

def outer (g y p q r s : ℝ) :=
  -(5*p*s+10*q*r)*(1/g+1/y) +
  (10*p^2*r+15*p*q^2)*(1/g^2-1/y^2) -
  20*p^3*q*(1/g^3+1/y^3) + 6*p^5*(1/g^4-1/y^4)

def inner (x : ℝ) := -12/(1+x)^4-4/(1+x)^3-4/(1-x)^3

def fifth (k d x : ℝ) :=
  d*outer (g k x) (1-g k x) (p k x) (q k x) (r k x) (s k) - inner x

lemma g_interior {k x : ℝ} (hk : k ∈ Ico (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1) :
    g k x ∈ Ioo (0:ℝ) 1 := by
  have h := hx.1
  have h' := hk.1
  have a : 0 < 1-x := sub_pos.mpr hx.2
  have b : k*(1-x) < 1 := by nlinarith only [mul_nonneg h' h.le,hk.2]
  have c := mul_lt_mul_of_pos_left b a
  have target : 1+k*(1-x)^2 < 2-x := by linarith
  unfold g
  refine ⟨by positivity, ?_⟩
  have t := mul_lt_mul_of_pos_left target (sq_pos_of_pos h)
  linarith only [t, mul_nonneg (sq_nonneg (1-x)) h.le, a]

lemma core_scale (g y p q r s w v : ℝ) :
    core (w^4*v*g) (w^4*v*y) (w^3*v*p) (w^2*v*q) (w*v*r) (v*s) =
      w^31*v^9 * core g y p q r s := by
  unfold core
  ring

lemma clear_outer {g y : ℝ} (hg : 0 < g) (hy : 0 < y) (p q r s : ℝ) :
    (g*y)^4 * outer g y p q r s = -core g y p q r s := by
  unfold outer core
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma pullback {a b w v x k : ℝ} (hw : w = 1+a) (hv : v = 1+2*b)
    (ha : w*x = a) (hb : v*k = b) :
    scaled a b = w^35*v^9 * (23*core (g k x) (1-g k x) (p k x) (q k x) (r k x) (s k)
        *(1+x)^4 - 100*(12+4*(1+x)+4*(1+x)^4*w^3)*(g k x*(1-g k x))^4) := by
  have c : w*(1-x)=1 := by linarith
  have i : w*(1-2*x)=1-a := by linarith
  have j : w*(2*x-1)=a-1 := by linarith
  have G : a^2*(w^2*v+b)=w^4*v*g k x := by
    unfold g
    calc
      _ = (w*x)^2*(w^2*v+v*k*(w*(1-x))^2) := by rw [ha,hb,c]; ring
      _ = _ := by ring
  have Y : w^4*v-a^2*(w^2*v+b)=w^4*v*(1-g k x) := by rw [G]; ring
  have P : 2*a*(w^2*v+b*(1-a))=w^3*v*p k x := by
    unfold p
    calc
      _ = 2*(w*x)*(w^2*v+v*k*(w*(1-x))*(w*(1-2*x))) := by rw [ha,hb,c,i]; ring
      _ = _ := by ring
  have Q : 2*(w^2*v+b*(w^2-6*a))=w^2*v*q k x := by
    unfold q
    have t : w^2*(1-6*x+6*x^2)=w^2-6*a := by
      linarith only [congrArg (fun z => w*x*z) c, ha]
    rw [← t,← hb]
    ring
  have R : 12*b*(a-1)=w*v*r k x := by rw [← j,← hb]; unfold r; ring
  have S : 24*b=v*s k := by rw [← hb]; unfold s; ring
  have o : w+a=w*(1+x) := by linarith
  unfold scaled
  dsimp only
  rw [← hw,← hv,Y,G,P,Q,R,S,o,core_scale]
  ring

lemma inner_neg {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : inner x < 0 := by
  have t := hx.1
  have u := sub_pos.mpr hx.2
  unfold inner
  rw [neg_div]
  have h : 0 < (12:ℝ)/(1+x)^4 := by positivity
  linarith [show 0 < (4:ℝ)/(1+x)^3 by positivity,show 0 < (4:ℝ)/(1-x)^3 by positivity]

set_option maxHeartbeats 1000000 in
theorem fifth_neg {x k d : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hk : k ∈ Ico (0:ℝ) (1/2))
    (hd : 23/100 ≤ d) : fifth k d x < 0 := by
  have h := hx.1
  have h' := hk.1
  have i := sub_pos.mpr hx.2
  have j : 0 < 1-2*k := by linarith [hk.2]
  let w := 1/(1-x)
  let v := 1/(1-2*k)
  have W : 0 < w := by unfold w; positivity
  have V : 0 < v := by unfold v; positivity
  have hw : w = 1 + w*x := by unfold w; field_simp; ring
  have hv : v = 1 + 2*(v*k) := by unfold v; field_simp; ring
  have u := scaled_pos (mul_pos W h) (mul_nonneg V.le h')
  rw [pullback hw hv rfl rfl] at u
  have t := pos_of_mul_pos_right u (by positivity)
  have H := g_interior hk hx
  have I := sub_pos.mpr H.2
  have L := H.1
  rw [← neg_eq_iff_eq_neg.mpr (clear_outer L I (p k x) (q k x) (r k x) (s k))] at t
  have F : 12+4*(1+x)+4*(1+x)^4*w^3 = -(1+x)^4*inner x := by
    unfold w inner
    field_simp
    ring
  rw [F] at t
  have E : (23/100)*outer (g k x) (1-g k x) (p k x) (q k x) (r k x) (s k) < inner x := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (g k x*(1-g k x))^4*(1+x)^4 by positivity)
    linarith only [t]
  have D : outer (g k x) (1-g k x) (p k x) (q k x) (r k x) (s k) < 0 := by
    linarith only [E,inner_neg hx]
  unfold fifth
  linarith only [E,mul_le_mul_of_nonpos_right hd D.le]

end Frankl.SignalFifth
