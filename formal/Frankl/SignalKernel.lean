module
public import Frankl.SignalLog

/-!
# A pointwise comparison for the shared sign

The mixed derivative of log entropy is negative on the open square
for every parameter from zero through one half.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalKernel
open Real Set SignalFifth SignalLog

def R (k x y : ℝ) := x*y*(1+k*(1-x)*(1-y))
def factor (k x y : ℝ) := 1+k*(1-2*x)*(1-y)
def slope (k x y : ℝ) := y*factor k x y
def cross (k x y : ℝ) := 1+k*(1-2*x)*(1-2*y)

variable {x y k : ℝ}

lemma swap (k x y : ℝ) : R k x y = R k y x := by unfold R; ring
lemma on_diagonal (k x : ℝ) : R k x x = g k x := by unfold R g; ring

lemma derivative (k x y : ℝ) : HasDerivAt (fun z => R k z y) (slope k x y) x := by
  have X := hasDerivAt_id' x
  convert (X.mul_const y).fun_mul
    ((((X.const_sub 1).const_mul k).mul_const (1-y)).const_add 1) using 1
  · rfl
  unfold slope factor; ring

lemma cross_derivative (k x y : ℝ) :
    HasDerivAt (fun z => slope k y z) (cross k x y) x := by
  have X := hasDerivAt_id' x
  convert X.fun_mul (((X.const_sub 1).const_mul (k*(1-2*y))).const_add 1) using 1
  · rfl
  unfold cross; ring

lemma range (hk : k ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) : x*y ≤ R k x y ∧ R k x y < y := by
  have h := hx.1
  have h' := hy.1
  have t := hk.1
  have a := sub_pos.mpr hx.2
  have b := sub_pos.mpr hy.2
  have i : k*(1-y) ≤ 1/2 := by linarith only [hk.2, mul_nonneg t h'.le]
  have j : x*(k*(1-y)) < 1 := by
    linarith only [hx.2, mul_le_mul_of_nonneg_left i h.le]
  unfold R
  constructor
  · linarith only [mul_nonneg (mul_pos h h').le (mul_nonneg (mul_nonneg t a.le) b.le)]
  · linarith only [mul_pos (mul_pos a h') (sub_pos.mpr j)]

lemma range_open (hk : k ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) : R k x y ∈ Ioo (0:ℝ) 1 :=
  ⟨(mul_pos hx.1 hy.1).trans_le (range hk hx hy).1,(range hk hx hy).2.trans hy.2⟩

lemma factor_lower (hk : k ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) :
    0 < 1-k*x*(1-y) ∧ 1-k*x*(1-y) ≤ factor k x y := by
  have a := sub_pos.mpr hx.2
  have b := sub_pos.mpr hy.2
  unfold factor
  constructor
  · linarith only [hk.2,mul_nonneg hk.1 a.le,mul_nonneg (mul_nonneg hk.1 hx.1.le) hy.1.le]
  · linarith only [mul_nonneg hk.1 (mul_pos a b).le]

lemma positive (hk : k ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) : 0 < slope k x y := by
  obtain ⟨a,b⟩ := factor_lower hk hx hy
  exact mul_pos hy.1 (a.trans_le b)

lemma ratio (hk : k ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) : 0 ≤ cross k x y ∧
    R k x y*(1-R k x y)*cross k x y ≤ slope k x y*slope k y x := by
  have a := sub_pos.mpr hx.2
  have b := sub_pos.mpr hy.2
  have c := mul_pos hx.1 hy.1
  obtain ⟨u,v⟩ := factor_lower hk hx hy
  obtain ⟨u',v'⟩ := factor_lower hk hy hx
  have d : k ≤ factor k x y*factor k y x := by
    have f := mul_le_mul v v' u'.le (u.trans_le v).le
    linarith only [f,hk.2,mul_nonneg hk.1 (add_pos c (mul_pos a b)).le,
      mul_nonneg (sq_nonneg k) (mul_pos c (mul_pos a b)).le]
  have df : k*(x*y) ≤ slope k x y*slope k y x := by
    unfold slope
    linarith only [mul_le_mul_of_nonneg_right d c.le]
  have eq : R k x y*cross k x y = slope k x y*slope k y x+k*(x*y)^2 := by
    unfold R slope cross factor; ring
  have p := mul_pos (positive hk hx hy) (positive hk hy hx)
  have g := (range_open hk hx hy).1
  have s := mul_nonneg hk.1 (sq_nonneg (x*y))
  constructor
  · exact nonneg_of_mul_nonneg_right (by rw [eq]; exact add_nonneg p.le s) g
  · have i := mul_le_mul (range hk hx hy).1 df (mul_nonneg hk.1 c.le) g.le
    linarith only [i,eq,congrArg (fun z => R k x y*z) eq,mul_nonneg g.le s]

def derivative_y (k y x : ℝ) := A (R k x y)*slope k y x

lemma decreasing (hk : k ∈ Icc (0:ℝ) (1/2)) (hy : y ∈ Ioo (0:ℝ) 1) :
    StrictAntiOn (derivative_y k y) (Ioo 0 1) := by
  have neg (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      ∃ d < (0:ℝ), HasDerivAt (derivative_y k y) d u := by
    have h := range_open hk hu hy
    obtain ⟨a,b⟩ := ratio hk hu hy
    have E := ((derivatives h).2.comp (h := fun z => R k z y) u (derivative k u y)).fun_mul
      (cross_derivative k u y)
    exact ⟨_,mixed h (positive hk hu hy) (positive hk hy hu) a b,E⟩
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro u hu
    obtain ⟨_,_,d⟩ := neg u hu
    exact d.continuousAt.continuousWithinAt
  · intro u hu
    obtain ⟨_,z,d⟩ := neg u (interior_subset hu)
    rwa [d.deriv]


lemma log_ineq (hk : k ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (lt : x < y) :
    L (g k x)+L (g k y) < 2*L (R k x y) := by
  let f (u : ℝ) := L (R k u y)-L (R k u x)
  have part {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun w => L (R k w v)) (derivative_y k u v) u := by
    unfold derivative_y
    rw [swap k v u]
    exact (derivatives (range_open hk hu hv)).1.comp (h := fun w => R k w v)
      u (derivative k u v)
  have der (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
      HasDerivAt f (derivative_y k u y-derivative_y k u x) u :=
    (part hu hy).fun_sub (part hu hx)
  have m : StrictAntiOn f (Ioo 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    · exact fun u hu => (der u hu).continuousAt.continuousWithinAt
    · intro u hu
      have h := interior_subset hu
      rw [(der u h).deriv]
      exact sub_neg.mpr (decreasing hk h hx hy lt)
  have h := m hx hy lt
  unfold f at h
  rw [on_diagonal,on_diagonal,swap k y x] at h
  linarith only [h]

theorem product_strict (hk : k ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (lt : x < y) :
    binEntropy (g k x)*binEntropy (g k y) < (binEntropy (R k x y))^2 := by
  have i := range_open hk hx hx
  have j := range_open hk hy hy
  rw [on_diagonal] at i j
  have a := binEntropy_pos i.1 i.2
  have b := binEntropy_pos j.1 j.2
  have t := log_ineq hk hx hy lt
  unfold L at t
  rw [← log_mul a.ne' b.ne',← Nat.cast_ofNat (R := ℝ) (n := 2), ← log_pow] at t
  by_contra! h
  have w := range_open hk hx hy
  exact (not_le.mpr t) (log_le_log (sq_pos_of_pos (binEntropy_pos w.1 w.2)) h)

lemma nonneg (hk : k ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : 0 ≤ binEntropy (R k x y) := by
  rcases hx.1.eq_or_lt with a|a
  · simp [← a,R]
  rcases hy.1.eq_or_lt with b|b
  · simp [← b,R]
  rcases hx.2.eq_or_lt with i|i
  · simpa [i,R] using binEntropy_nonneg hy.1 hy.2
  rcases hy.2.eq_or_lt with j|j
  · simpa [j,R] using binEntropy_nonneg hx.1 hx.2
  have h := range_open hk ⟨a,i⟩ ⟨b,j⟩
  exact binEntropy_nonneg h.1.le h.2.le

theorem product (hk : k ∈ Icc (0:ℝ) (1/2)) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    √(binEntropy (g k x)) * √(binEntropy (g k y)) ≤ binEntropy (R k x y) := by
  have u := nonneg hk hx hx
  have v := nonneg hk hy hy
  rw [on_diagonal] at u v
  rw [← sqrt_mul u, sqrt_le_iff]
  refine ⟨nonneg hk hx hy,?_⟩
  rcases hx.1.eq_or_lt with a|a
  · simpa [← a,g] using sq_nonneg (binEntropy (R k 0 y))
  rcases hy.1.eq_or_lt with b|b
  · simpa [← b,g] using sq_nonneg (binEntropy (R k x 0))
  rcases hx.2.eq_or_lt with i|i
  · simpa [i,g] using sq_nonneg (binEntropy (R k 1 y))
  rcases hy.2.eq_or_lt with j|j
  · simpa [j,g] using sq_nonneg (binEntropy (R k x 1))
  rcases lt_trichotomy x y with t|t|t
  · exact (product_strict hk ⟨a,i⟩ ⟨b,j⟩ t).le
  · rw [t,on_diagonal,sq]
  · rw [swap, mul_comm]
    exact (product_strict hk ⟨b,j⟩ ⟨a,i⟩ t).le

end Frankl.SignalKernel
