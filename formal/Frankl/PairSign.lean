module

public import Frankl.Dozen

/-!
# Polynomial sign in the diameter comparison

The two polynomial identities include boundary points. In the interior
they control the logarithmic ratios and the mixed derivative. The
coefficient expansion uses the nonnegative variables 50*p-15, 23-50*p,
t and 1-t on the stated rectangle.
-/

@[expose] public section
noncomputable section
namespace Frankl.PairSign

def mixed (p d : ℝ) : ℝ :=
  let v := 1-p
  let z := v-d
  let h := z*(p-d)
  let b := 1-2*v^2+z^2
  (1618*v*(1-2*p)*d^2-191*(d-p*v)*(d^2+h))*b*(2*v-d) -
    1000*d^2*h*(-4*b*(2*v-d)+4*z*(2*v-z)*(2*v-d)+8*z*b)

def block (u v a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) : ℝ :=
  a₀*v^6 + a₁*u*v^5 + a₂*u^2*v^4 + a₃*u^3*v^3 +
  a₄*u^4*v^2 + a₅*u^5*v + a₆*u^6

def polynomial (x y u v : ℝ) : ℝ :=
  y^8*block u v
    11964610678125000 91925594146093750 288492071984375000 471302487226562500
    422386432421875000 197069914062500000 37455859375000000 +
  x^1*y^7*block u v
    72548181247500000 570860729958750000 1826911781262500000 3024958298187500000
    2730671662500000000 1275981837500000000 241681250000000000 +
  x^2*y^6*block u v
    190294783637000000 1535257941548625000 5012861730195000000 8404840020468750000
    7624032199687500000 3554891988750000000 667865687500000000 +
  x^3*y^5*block u v
    281200993100300000 2329798294470450000 7767878490422500000 13173306822362500000
    11969821829250000000 5542091348500000000 1026492800000000000 +
  x^4*y^4*block u v
    254999480471450000 2174605827785362500 7412856438196750000 12695425919804375000
    11504248088106250000 5253105716175000000 951412281250000000 +
  x^5*y^3*block u v
    144432680992452000 1272060792857298000 4441510160598860000 7663465734046100000
    6879229156104000000 3065900029700000000 536719250000000000 +
  x^6*y^2*block u v
    49421989118707200 451919083446973800 1620723432678304000 2805997614679070000
    2467219041549500000 1054260439550000000 175168937500000000 +
  x^7*y^1*block u v
    9185300534190240 88011059590874160 325672317930514400 561519527937340000
    473216840962000000 186825294700000000 28437500000000000 +
  x^8*block u v
    686346260231016 7022477832491574 27039077159945400 45684340354682500
    35053727050875000 11470451862500000 1428034375000000

set_option maxHeartbeats 3000000 in
lemma expansion (p t : ℝ) :
    400^8 * mixed p (p*(1-p)+t*p^2) =
      p^4 * polynomial (50*p-15) (23-50*p) t (1-t) := by
  unfold mixed polynomial block
  ring

set_option maxHeartbeats 1200000 in
theorem sign {p t : ℝ} (hp : 3/10 ≤ p) (hq : p ≤ 46/100) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ mixed p (p*(1-p)+t*p^2) := by
  have hx : 0 ≤ 50*p-15 := by linarith
  have hy : 0 ≤ 23-50*p := by linarith
  have hv : 0 ≤ 1-t := by linarith
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 400^8 by norm_num)
  rw [expansion]
  unfold polynomial block
  positivity

theorem sign_interval {p d : ℝ} (hp : 3/10 ≤ p) (hq : p ≤ 46/100)
    (hd : p*(1-p) ≤ d) (he : d ≤ p) :
    0 ≤ mixed p d := by
  have h : 0 < p := by linarith
  let t := (d-p*(1-p))/p^2
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hd) (sq_nonneg _)
  have hu : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < p^2)]
    linarith
  have eq : p*(1-p)+t*p^2 = d := by
    unfold t
    rw [div_mul_cancel₀ _ (by positivity : p^2 ≠ 0)]
    ring
  simpa only [eq] using sign hp hq ht hu

theorem odds {p d : ℝ} (hq : p ≤ 1/2)
    (hd : p*(1-p) ≤ d) (he : d ≤ p) :
    (2*(1-p)-d)^2*(p-d) ≤ (1-p-d)*(1-2*(1-p)^2+(1-p-d)^2) := by
  have h₁ : 0 ≤ d-p*(1-p) := by linarith
  have h₂ : 0 ≤ 2-4*p+(p-d) := by linarith
  linarith only [mul_nonneg h₁ h₂]
