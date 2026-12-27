module
public import Frankl.WeightedBit

/-!
# Charging entropy at a prefix of at most three coordinates

The list is chosen before the suffix order. Taking a nonpositive
adjustment to its gain allows two different estimates of the suffix
to use that same list. A shorter list frees more middle positions.
-/
@[expose] public section
noncomputable section
namespace Frankl.PrefixReserve

def penalty (d t x : ℝ) : ℝ := max 0 (d*(t-x))

lemma unadjusted {d t x g : ℝ} : g-penalty d t x ≤ g :=
  sub_le_self _ (le_max_left _ _)

lemma corrected {d t x g : ℝ} : g-penalty d t x ≤ g+d*(x-t) := by
  unfold penalty
  linarith only [le_max_right 0 (d*(t-x))]

lemma constant_lower {d t x z l : ℝ} (hd : 0 ≤ d)
    (ht : 0 ≤ t) (htx : 0 ≤ x) :
    z-l*x-d*t ≤ z-l*x-penalty d t x := by
  unfold penalty
  exact sub_le_sub_left (max_le (mul_nonneg hd ht)
    (mul_le_mul_of_nonneg_left (sub_le_self t htx) hd)) _

lemma tangent {d t h x u v z l : ℝ} (hd : 0 ≤ d) (hl : d ≤ l)
    (hx : x ≤ h+u) (hv : v ≤ u) :
    z-l*(h+u)-penalty d t (h+v) ≤ z-l*x-penalty d t x := by
  unfold penalty
  have h₁ := le_max_left 0 (d*(t-(h+v)))
  have h₂ := le_max_right 0 (d*(t-(h+v)))
  rcases le_total (d*(t-x)) 0 with p|p
  · rw [max_eq_left p]
    linarith only [h₁,mul_le_mul_of_nonneg_left hx (hd.trans hl)]
  · rw [max_eq_right p]
    linarith only [h₂,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left hv hd]

lemma cover {a M d t x : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ a) (hd : a ≤ M*d) :
    a*(t-x) ≤ M*penalty d t x := by
  unfold penalty
  rcases le_total t x with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr h)).trans
      (mul_nonneg hm (le_max_left _ _))
  · calc
      _ ≤ M*d*(t-x) := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hm

lemma join {a M d t x H f s g : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ a) (hd : a ≤ M*d)
    (hs : f-a*(H-x) ≤ s) :
    M*(g-penalty d t x) + f-a*(H-t) ≤ M*g+s := by
  linarith only [cover (t:=t) (x:=x) hm ha hd,hs]

lemma shorter {a f t x h n j : ℝ} (ha : 0 ≤ a) (hx : h ≤ x)
    (hc : a*(t-h) ≤ j*f) :
    n*f+a*t ≤ (n+j)*f+a*x := by
  linarith only [hc,mul_le_mul_of_nonneg_left hx ha]

lemma middle {a x c j k u v : ℝ} (hx : u ≤ x) (hy : x ≤ v)
    (ha : 0 ≤ a) (h : c*x+j ≤ k) :
    min (c*u) (c*v)+j+a*u ≤ k+a*x := by
  rcases le_total c 0 with p|p
  · linarith only [h,min_le_right (c*u) (c*v),mul_le_mul_of_nonpos_left hy p,
      mul_le_mul_of_nonneg_left hx ha]
  · linarith only [h,min_le_left (c*u) (c*v),mul_le_mul_of_nonneg_left hx p,
      mul_le_mul_of_nonneg_left hx ha]

lemma segment {x y w l r t A B n m : ℝ} (h : x+y=1) (hw : w ≤ x) (hp : r ≤ l)
    (ha : m ≤ A+r*x) (hb : n*t ≤ B+l*y) :
    m+n*t-l+(l-r)*w ≤ A+B := by
  linarith only [ha,hb,congrArg (fun x => l*x) h,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hp)]

lemma average_cap {x s t n m : ℝ} (hm : 0 < m)
    (h : m*x ≤ n*(x+s)) (hu : x+s ≤ t) (hn : 0 ≤ n) :
    x ≤ n*t/m := by
  rw [le_div_iff₀ hm,mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left hu hn)

end Frankl.PrefixReserve
