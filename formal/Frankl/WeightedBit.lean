module
public import Frankl.SignalMean

/-!
# Factored bounds for the loss in one conditional bit

A scalar diagonal inequality with two nonnegative factors suffices.
Their expectations can be bounded separately. The first factor may
be set to zero at the deterministic forecast one.
-/
@[expose] public section
noncomputable section
namespace Frankl.WeightedBit
open Real SignalMean SignalGram

lemma product {u v a b c d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : u ≤ a*b) (k : v ≤ c*d) :
    2*√u*√v ≤ a*d+b*c := by
  have t := mul_le_mul h k hv (mul_nonneg ha hb)
  have s : (2*√u*√v)^2 ≤ (a*d+b*c)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hu,Real.sq_sqrt hv]
    linarith only [t,sq_nonneg (a*d-b*c)]
  exact le_of_sq_le_sq s (by positivity)

lemma factored {x y a b c d : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : deficit x x ≤ a*b) (k : deficit y y ≤ c*d) :
    2*deficit x y ≤ a*d+b*c := by
  linarith only [comparison hx hy,product (diagonal hx) (diagonal hy) ha hb hc hd h k]

variable {I : Type*} [Fintype I] {w x : I → ℝ}

theorem mean (hw : Law w) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    {a b : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, deficit (x i) (x i) ≤ a i*b i) :
    2*E w x*E w (bitH x) ≤ pair w (iidH x) + E w a*E w b := by
  have q : pair w (fun i j => 2*(x i*bitH x j+bitH x i*x j)) ≤
      pair w (fun i j => 2*iidH x i j+(a i*b j+b i*a j)) := by
    apply pair_mono hw
    intro i j
    have k := factored (hx i) (hx j) (ha i) (hb i) (ha j) (hb j) (h i) (h j)
    unfold bitH iidH
    unfold deficit at k
    linarith only [k]
  rw [pair_const,pair_add,pair_mul,pair_mul,pair_add,pair_const,pair_add,pair_mul,pair_mul] at q
  linarith only [q]

def cap (g x : ℝ) := min (binEntropy x) (g*(1-x))
def atom (x : ℝ) := if x=1 then 0 else x
def price (A D g x : ℝ) := A*binEntropy x-(A-D)*cap g x

lemma cap_nonneg {g x : ℝ} (hg : 0 ≤ g) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ cap g x := le_min (binEntropy_nonneg hx.1 hx.2)
      (mul_nonneg hg (sub_nonneg.mpr hx.2))

lemma price_eq (A D g x : ℝ) :
    price A D g x = D*binEntropy x+(A-D)*max 0 (binEntropy x-g*(1-x)) := by
  unfold price cap
  rcases le_total (binEntropy x) (g*(1-x)) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    ring

lemma price_nonneg {A D g x : ℝ} (hd : 0 ≤ D) (ha : D ≤ A)
    (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ price A D g x := by
  rw [price_eq]
  exact add_nonneg (mul_nonneg hd (binEntropy_nonneg hx.1 hx.2))
    (mul_nonneg (sub_nonneg.mpr ha) (le_max_left _ _))

lemma atom_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ atom x := by
  unfold atom
  split
  · exact le_rfl
  · exact h

lemma revise {x t A D g : ℝ}
    (h : deficit x x ≤ (x+t*binEntropy x)*price A D g x) :
    deficit x x ≤ (atom x+t*binEntropy x)*price A D g x := by
  by_cases a : x=1
  · simp [a,deficit,atom]
  · simpa [atom,a] using h


theorem estimate {A D g t U : ℝ}
    (hw : Law w) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (hd : 0 ≤ D) (ha : D ≤ A)
    (h : ∀ y ∈ Set.Icc (0:ℝ) 1,
      deficit y y ≤ (y+t*binEntropy y)*price A D g y)
    (hu : E w (fun i => atom (x i)) + t*E w (bitH x) ≤ U) :
    2*E w x*E w (bitH x) ≤ pair w (iidH x) +
      U*(A*E w (bitH x) - (A-D)*E w (fun i => cap g (x i))) := by
  have h₀ (i : I) : 0 ≤ atom (x i)+t*bitH x i :=
    add_nonneg (atom_nonneg (hx i).1)
      (mul_nonneg ht (binEntropy_nonneg (hx i).1 (hx i).2))
  have h₁ (i : I) : 0 ≤ price A D g (x i) := price_nonneg hd ha (hx i)
  have q := mean hw hx h₀ h₁ (fun i => revise (h (x i) (hx i)))
  rw [SignalMean.add,SignalMean.mul] at q
  refine q.trans (add_le_add le_rfl ?_)
  have r := mul_le_mul_of_nonneg_right hu (SignalMean.nonneg hw h₁)
  have convert : E w (fun i => price A D g (x i)) =
      A*E w (bitH x) - (A-D)*E w (fun i => cap g (x i)) := by
    unfold price bitH
    rw [SignalMean.sub,SignalMean.mul,SignalMean.mul]
  rw [← convert]
  exact r

lemma balance {q b k z R U A D l η : ℝ} (he : η ≤ 1) (hk : k ≤ b)
    (hu : A*U ≤ R) (hr : (1-η)*R ≤ (1-η)*2*q-l)
    (h : 2*q*b ≤ z+U*(A*b-(A-D)*k)) (hb : 0 ≤ b) :
    (1-η)*(R-D*U)*k + η*z ≤ z-l*b := by
  have e := sub_nonneg.mpr he
  linarith only [mul_nonneg e (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hk)),
    mul_le_mul_of_nonneg_right hr hb,mul_le_mul_of_nonneg_left h e]

theorem retain {A D g t U R l η z : ℝ}
    (hw : Law w) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (hd : 0 ≤ D) (ha : D ≤ A)
    (h : ∀ y ∈ Set.Icc (0:ℝ) 1,
      deficit y y ≤ (y+t*binEntropy y)*price A D g y)
    (hu : E w (fun i => atom (x i)) + t*E w (bitH x) ≤ U)
    (he : η ≤ 1) (hr : A*U ≤ R)
    (hq : (1-η)*R ≤ (1-η)*2*E w x-l)
    (hz : pair w (iidH x) ≤ z) :
    (1-η)*(R-D*U)*E w (fun i => cap g (x i)) + η*z ≤ z-l*E w (bitH x) := by
  have sub : E w (fun i => cap g (x i)) ≤ E w (bitH x) :=
    mono hw (fun i => min_le_left _ _)
  exact balance he sub hr hq
    ((estimate hw hx ht hd ha h hu).trans (add_le_add hz le_rfl))
    (SignalMean.nonneg hw fun i => binEntropy_nonneg (hx i).1 (hx i).2)

lemma crossbound {a b c d : ℝ} :
    min a b + min c d ≤ min (a+c) (b+d) :=
  le_min (add_le_add (min_le_left _ _) (min_le_left _ _))
    (add_le_add (min_le_right _ _) (min_le_right _ _))

lemma cap_add {a b v z k g : ℝ} (h : a+b ≤ k) :
    min a (g*v)+min b (g*z) ≤ min k (g*(v+z)) := by
  rw [mul_add]
  exact (crossbound).trans (min_le_min h le_rfl)

lemma edge_cap {a b v z k g : ℝ} (h : a+b ≤ k) (ha : a ≤ g*v) :
    a+min b (g*z) ≤ min k (g*(v+z)) := by
  simpa only [min_eq_left ha] using cap_add (v:=v) (z:=z) (g:=g) h

end Frankl.WeightedBit
