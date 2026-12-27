module
public import Frankl.SignalFamily
public import Frankl.CouplingVariation

/-!
# Binary entropy for a common uniform threshold

All quantities here are in bits. The argument of h is an omission
probability. We will use the larger square-root profile above one half.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonBinary
open Real Set

def h (x : ℝ) := binEntropy x / log 2
def profile (x : ℝ) := if x ≤ 1/2 then h x else √(h x)

lemma ln : 0 < log 2 := log_pos (by norm_num)

@[simp] lemma h0 : h 0 = 0 := by simp [h]
@[simp] lemma h1 : h 1 = 0 := by simp [h]
@[simp] lemma half : h (1/2) = 1 := by
  rw [one_div,h,binEntropy_two_inv,div_self ln.ne']

variable {x y : ℝ}

lemma nn (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ h x :=
  div_nonneg (binEntropy_nonneg hx.1 hx.2) ln.le

lemma unit (x : ℝ) : h x ≤ 1 :=
  (div_le_iff₀ ln).mpr (by rw [one_mul]; exact binEntropy_le_log_two)

lemma symm (x : ℝ) : h (1-x) = h x := by simp [h]

lemma chord (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    a*h x+b*h y ≤ h (a*x+b*y) := by
  have u := strictConcave_binEntropy.concaveOn.2 hx hy ha hb e
  simp only [smul_eq_mul] at u
  unfold h
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right u ln.le

lemma lower (hx : x ∈ Icc (0:ℝ) (1/2)) : 2*x ≤ h x := by
  have t := chord (x := 1/2) (y := 0) (by norm_num) ⟨le_rfl,zero_le_one⟩
    (show 0 ≤ 2*x by linarith [hx.1]) (show 0 ≤ 1-2*x by linarith [hx.2]) (by ring)
  rwa [half,h0,mul_one,mul_zero,add_zero,add_zero,
    show 2*x*(1/2)=x by ring] at t

lemma high (hx : x ∈ Icc (1/2:ℝ) 1) : 2*(1-x) ≤ h x := by
  rw [← symm]
  exact lower ⟨sub_nonneg.mpr hx.2,by linarith [hx.1]⟩

lemma decreasing (hx : 1/2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : h y ≤ h x := by
  rw [one_div] at hx
  exact div_le_div_of_nonneg_right (binEntropy_strictAntiOn.antitoneOn
    ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩ hxy) ln.le

lemma secant (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : (1-y)*h x ≤ (1-x)*h y := by
  rcases (hxy.trans hy).eq_or_lt with a|a
  · have : y=1 := by linarith
    simp [a,this]
  have t := sub_pos.mpr a
  have s : (1-y)/(1-x)+(y-x)/(1-x)=1 := by field_simp; ring
  have u := chord (x := x) (y := 1) ⟨hx,a.le⟩ ⟨zero_le_one,le_rfl⟩
    (div_nonneg (sub_nonneg.mpr hy) t.le) (div_nonneg (sub_nonneg.mpr hxy) t.le) s
  rw [h1,mul_zero,add_zero,mul_one,
    show (1-y)/(1-x)*x+(y-x)/(1-x)=y by field_simp; ring] at u
  rw [div_mul_eq_mul_div,div_le_iff₀ t,mul_comm (h y)] at u
  exact u

lemma profile_range (hx : x ∈ Icc (0:ℝ) 1) :
    h x ≤ profile x ∧ 0 ≤ profile x ∧ profile x ≤ 1 := by
  have a := nn hx
  have b := unit x
  unfold profile
  split
  · exact ⟨le_rfl,a,b⟩
  · exact ⟨le_sqrt_of_sq_le (by nlinarith), sqrt_nonneg _,sqrt_le_iff.mpr ⟨by norm_num,
      by simpa using b⟩⟩

lemma ordered (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (u : x ≤ y) :
    profile x*profile y ≤ h x := by
  by_cases b : x ≤ 1/2
  · rw [show profile x=h x by simp only [profile,b,ite_true]]
    exact mul_le_of_le_one_right (nn hx) (profile_range hy).2.2
  have f := lt_of_not_ge b
  have g := f.trans_le u
  simp only [profile,ite_eq_right b,ite_eq_right g.not_ge]
  exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (decreasing f.le u hy.2))
    (sqrt_nonneg _)).trans_eq (mul_self_sqrt (nn hx))

lemma product (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    profile x * profile y ≤ h (min x y) := by
  rcases le_total x y with t|t
  · rw [min_eq_left t]; exact ordered hx hy t
  rw [min_eq_right t,mul_comm]; exact ordered hy hx t

lemma marked (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    {a b : ℝ} (ha : a = 0 ∨ (a = 1 ∧ x = 1)) (hb : b = 0 ∨ (b = 1 ∧ y = 1)) :
    profile x*profile y + (a*h y+h x*b) ≤ h (min x y) := by
  have v : profile 1 = 0 := by norm_num [profile]
  rcases ha with rfl|⟨rfl,rfl⟩
  · rcases hb with rfl|⟨rfl,rfl⟩
    · simpa using product hx hy
    · simp [v,min_eq_left hx.2]
  · simp [v,min_eq_right hy.2]

lemma logratio {x y : ℝ} (hy : 0 < y) :
    x*log (x/y)=x*log x-x*log y := by
  by_cases hx : x=0
  · simp [hx]
  rw [log_div hx hy.ne',mul_sub]

lemma tangent (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    2*(x-y)^2 ≤ (h y-h x)*log 2-(log y-log (1-y))*(x-y) := by
  let z (x : ℝ) (r : Bool) := if r then x else 1-x
  have f (t : ℝ) : ∑ r, z t r = 1 := by simp [z]
  have a : ∀ r, 0 < z y r := by rintro (_|_); exact sub_pos.mpr hy.2; exact hy.1
  have b : ∀ r, 0 ≤ z x r := by rintro (_|_); exact sub_nonneg.mpr hx.2; exact hx.1
  have k := CouplingVariation.pinsker (z y) (z x) a b (f _) (f _)
  simp only [Fintype.sum_bool,z,Bool.false_eq_true,ite_false,ite_true] at k
  have m : (max (x-y) 0+max (1-x-(1-y)) 0)^2=(x-y)^2 := by
    rcases le_total x y with i|i
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
  rw [m,logratio hy.1,logratio (sub_pos.mpr hy.2)] at k
  unfold h
  rw [sub_mul,div_mul_cancel₀ _ ln.ne',div_mul_cancel₀ _ ln.ne']
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  linarith only [k]

end Frankl.CommonBinary
