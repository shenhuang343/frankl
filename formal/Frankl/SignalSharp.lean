module
public import Frankl.SignalRoot
public import Frankl.SignalKernel

/-!
# Sharp scalar comparison and the obstruction at equality

The same nonnegative product is an upper bound for the independent
defect and a lower bound for the weighted shared entropy.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalSharp
open Real Set SignalRoot SignalGram SignalKernel SignalFifth

def psi (x : ℝ) := √(deficit x x)

variable {t k d x y : ℝ}

lemma independent (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*binEntropy y + y*binEntropy x ≤ binEntropy (x*y)+psi x*psi y :=
  sub_le_iff_le_add'.mp (SignalGram.comparison hx hy)

lemma shared (p : Parameters t k d) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    psi x*psi y ≤ d*binEntropy (R k x y) := by
  have u : 0 ≤ d := by linarith only [p.min_d]
  have bound {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
      psi z ≤ √d * √(binEntropy (g k z)) := by
    rw [← sqrt_mul u]
    exact sqrt_le_sqrt (p.majorant hz)
  have a := mul_le_mul (bound hx) (bound hy) (sqrt_nonneg _) (by positivity)
  have b := mul_le_mul_of_nonneg_left
    (product (show k ∈ Icc (0:ℝ) (1/2) from ⟨p.coeff.1,p.coeff.2.le⟩) hx hy) u
  rw [mul_mul_mul_comm (√d) _ (√d) _,mul_self_sqrt u] at a
  exact a.trans b

theorem two_sided (p : Parameters t k d) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : deficit x y ≤ psi x*psi y ∧
    psi x*psi y ≤ d*binEntropy (R k x y) :=
  ⟨SignalGram.comparison hx hy,shared p hx hy⟩

theorem marked (p : Parameters t k d) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    {a b : ℝ} (ha : a = 0 ∨ (a = 1 ∧ x = 1)) (hb : b = 0 ∨ (b = 1 ∧ y = 1)) :
    psi x*psi y + d*(a*binEntropy y+b*binEntropy x) ≤ d*binEntropy (R k x y) := by
  rcases ha with rfl|⟨rfl,rfl⟩
  · rcases hb with rfl|⟨rfl,rfl⟩
    · simpa using shared p hx hy
    · simp [psi,deficit,R]
  · simp [psi,deficit,R]

lemma valid_coin (p : Parameters t k d) (hx : x ∈ Icc (0:ℝ) 1) :
    x-√k*x*(1-x) ∈ Icc (0:ℝ) 1 ∧ x+√k*x*(1-x) ∈ Icc (0:ℝ) 1 := by
  have e : √k ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num,by linarith [p.coeff.2]⟩
  have a := sub_nonneg.mpr hx.2
  have b := mul_nonneg (mul_nonneg (sqrt_nonneg k) hx.1) a
  have c := mul_le_mul_of_nonneg_right e (mul_nonneg hx.1 a)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith only [hx.1,hx.2,b,c,sq_nonneg (1-x),sq_nonneg x]

lemma sign_mean (hk : 0 ≤ k) (x y : ℝ) :
    ((x-√k*x*(1-x))*(y-√k*y*(1-y))+(x+√k*x*(1-x))*(y+√k*y*(1-y)))/2 =
      R k x y := by
  unfold R
  linarith only [congrArg (fun z => x*y*(1-x)*(1-y)*z) (sq_sqrt hk)]

/-- A pointwise bridge with independent weight a, product weight 1-a
and target c/2 can be tested just at (1,t) and (t,t). -/
theorem optimal (p : Parameters t k d) (u : ℝ → ℝ) {a c : ℝ} (ha' : a ≤ 1)
    (cap : ∀ z ∈ Icc (0:ℝ) 1, u z^2 ≤ log 2)
    (zero : u 1 = 0)
    (bridge : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      c/2 * (x*binEntropy y + y*binEntropy x) ≤
        a*binEntropy (x*y)+(1-a)*(u x*u y)) : c ≤ 2/(1+d) := by
  have h := SignalRoot.interior p.root
  have q : t ∈ Icc (0:ℝ) 1 := ⟨h.1.le,h.2.le⟩
  have v := bridge 1 ⟨zero_le_one,le_rfl⟩ t q
  simp only [one_mul, binEntropy_one,mul_zero,zero,zero_mul,add_zero] at v
  have c1 := le_of_mul_le_mul_right v (binEntropy_pos h.1 h.2)
  have l : u t^2 ≤ log 2 := cap t q
  have b := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ha')
  have D := p.value
  unfold deficit at D
  have j : binEntropy (t*t) ≤ log 2 := binEntropy_le_log_two
  have mix := bridge t q t q
  have Z : a*binEntropy (t*t)+(1-a)*(u t*u t) ≤
      c/2*binEntropy (t*t)+(1-c/2)*log 2 := by
    linarith only [b,mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr j)]
  apply (le_div_iff₀ (show 0 < 1+d by linarith [p.min_d])).mpr
  apply le_of_mul_le_mul_right _ (log_pos (show (1:ℝ)<2 by norm_num))
  linarith only [mix,Z,congrArg (fun z => c*z) D]

end Frankl.SignalSharp
