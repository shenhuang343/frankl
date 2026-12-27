module

public import Frankl.Collision

/-!
# Mixing the two classes of clipped forecast values

The analytic reduction and the scalar certificates are external. Here
we check the quadratic interpolation, the split at the price threshold,
and the transfer to an arbitrary absence probability above the cutoff.
-/

@[expose] public section
noncomputable section

namespace Frankl.Cap

def mix (x y u : ℝ) : ℝ := u*x+(1-u)*y
def quad (a b c u : ℝ) : ℝ := u^2*a+2*u*(1-u)*b+(1-u)^2*c

theorem quad_interp {a b c : ℝ} (gap : a+c ≤ 2*b)
    (x y : ℝ) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    mix (quad a b c x) (quad a b c y) t ≤ quad a b c (mix x y t) := by
  have h := mul_nonneg (mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi))
    (sq_nonneg (x-y))) (sub_nonneg.mpr gap)
  simp only [mix,quad]
  linarith only [h]

theorem quad_box {a b c x y u v : ℝ} (gap : a+c ≤ 2*b)
    (lo : x ≤ u) (hi : u ≤ y)
    (left : v ≤ quad a b c x) (right : v ≤ quad a b c y) :
    v ≤ quad a b c u := by
  rcases (lo.trans hi).eq_or_lt with e|h
  · rwa [le_antisymm (e ▸ hi : u ≤ x) lo]
  let t := (y-u)/(y-x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h.le)
  have hr : t ≤ 1 := (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)
  have eq : mix x y t = u := by
    unfold mix t
    have hp := sub_pos.mpr h
    field_simp
    ring
  have w := quad_interp gap x y ht hr
  rw [eq] at w
  unfold mix at w
  linarith only [w,mul_le_mul_of_nonneg_left left ht,
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hr)]

/-- The price is above threshold at 1. The only possible
interior breakpoint has price exactly v. -/
theorem price_cut {a b u v : ℝ} (hi : v < a) (lo : b ≤ v) :
    0 ≤ (v-b)/(a-b) ∧ (v-b)/(a-b) < 1 ∧
    mix a b ((v-b)/(a-b)) = v ∧
    (mix a b u ≤ v ↔ u ≤ (v-b)/(a-b)) := by
  have h := sub_pos.mpr (lo.trans_lt hi)
  refine ⟨div_nonneg (sub_nonneg.mpr lo) h.le,(div_lt_one h).mpr (by linarith),?_,?_⟩
  · unfold mix
    field_simp
    ring
  · rw [le_div_iff₀ h]
    unfold mix
    constructor <;> intro z <;> linarith

/-- The lower endpoint q0 gives both a growth comparison and a
price comparison after replacing the conditional mean of the clipped
entropy by its lower estimate q*z. -/
theorem transfer {q q0 G e z m v k : ℝ}
    (small : 0 < q0) (lo : q0 ≤ q) (hi : q ≤ 1) (mean : q*z ≤ m)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (hz' : z ≤ G) (he : 0 ≤ e) (hk : 1 ≤ k)
    (below : z ≤ v → k*e ≤ q0*G)
    (above : v ≤ z → e ≤ q0*G+(1-q0)*(z-v)) :
    (m ≤ q0*v → k*e ≤ q*G) ∧
    (q0*v ≤ m → (1-q)*(q0*v) ≤ q*(q*G-e) + (1-q)*m) := by
  have zlo := mul_le_mul_of_nonneg_right lo hz
  have gl := mul_le_mul_of_nonneg_right lo (hz.trans hz')
  have qp := small.trans_le lo
  constructor
  · intro hm
    have hv := le_of_mul_le_mul_left (zlo.trans (mean.trans hm)) small
    exact (below hv).trans gl
  intro hm
  have hp := sub_nonneg.mpr hi
  rcases le_total z v with h|h
  · have gg : 0 ≤ q*G-e := by
      linarith [below h,mul_le_mul_of_nonneg_right hk he]
    have mm := mul_le_mul_of_nonneg_left hm hp
    have gg' := mul_nonneg qp.le gg
    linarith only [mm,gg']
  · have g : e ≤ q*G+(1-q)*(z-v) := by
      nlinarith only [above h, mul_nonneg (sub_nonneg.mpr lo)
        (show 0 ≤ G-z+v by linarith)]
    have hh := mul_le_mul_of_nonneg_left g qp.le
    nlinarith only [hh,mul_le_mul_of_nonneg_left mean hp,
      mul_nonneg (mul_nonneg hp (sub_nonneg.mpr lo)) hv]

end Frankl.Cap
