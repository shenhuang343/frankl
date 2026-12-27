module
public import Frankl.Dozen

/-!
# A dimension-sensitive power test

Center every missing-bit vector along the unit weight vector. In the
binomial expansion all orders are Gram kernels. At order two we use
an orthogonal projection of rank one less than the dimension.
-/
@[expose] public section
noncomputable section
namespace Frankl.RowPower
open Finset

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

def innerSum (u v : ι → ℝ) := ∑ i, u i * v i
def quad (b : Ω → ℝ) (Y : Ω → ι → ℝ) (k : ℕ) :=
  ∑ a : Ω × Ω, b a.1 * b a.2 * innerSum (Y a.1) (Y a.2)^k

lemma quad_nonneg (b : Ω → ℝ) (Y : Ω → ι → ℝ) (k : ℕ) :
    0 ≤ quad b Y k := by
  have h := Dozen.cross_powers k (fun _ : ι => 1) Y b
  simp only [one_mul,Dozen.indexMass,prod_const_one] at h
  unfold quad innerSum
  rw [h]
  exact sum_nonneg fun _ _ => sq_nonneg _

def moment (b : Ω → ℝ) (Y : Ω → ι → ℝ) (i j : ι) :=
  ∑ x, b x * (Y x i * Y x j)

lemma quad_two (b : Ω → ℝ) (Y : Ω → ι → ℝ) :
    quad b Y 2 = ∑ i, ∑ j, moment b Y i j ^ 2 := by
  have h (x : Ω × Ω) :
      b x.1 * b x.2 * innerSum (Y x.1) (Y x.2)^2 =
      ∑ i, ∑ j, (b x.1 * (Y x.1 i * Y x.1 j)) * (b x.2 * (Y x.2 i * Y x.2 j)) := by
    rw [innerSum,pow_two,sum_mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  unfold quad
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    simp only [moment,Fintype.sum_prod_type,pow_two,sum_mul_sum]

section Projection
variable [DecidableEq ι]

def proj (u : ι → ℝ) (i j : ι) := (if i=j then (1:ℝ) else 0) - u i * u j

lemma proj_mul (u z : ι → ℝ) (i : ι) :
    ∑ j, proj u i j * z j = z i - u i * innerSum u z := by
  simp only [proj,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq,
    mem_univ,ite_true,mul_assoc,← mul_sum,innerSum]

lemma proj_size (u : ι → ℝ) (hu : innerSum u u = 1) :
    ∑ i, ∑ j, proj u i j ^ 2 = (Fintype.card ι:ℝ)-1 := by
  have h (i : ι) : innerSum u (proj u i) = 0 := by
    unfold innerSum
    simp_rw [mul_comm (u _) (proj u i _)]
    rw [proj_mul u u i,hu]; ring
  have eq (i : ι) : ∑ j, proj u i j ^2 = 1-u i*u i := by
    simp only [sq]
    rw [proj_mul u (proj u i) i,h]
    simp [proj]
  simp only [eq,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact congrArg (fun x : ℝ => (Fintype.card ι:ℝ)-x) hu

lemma proj_inner (u : ι → ℝ) (b : Ω → ℝ) (Y : Ω → ι → ℝ)
    (hy : ∀ x, innerSum u (Y x) = 0) :
    ∑ i, ∑ j, proj u i j * moment b Y i j =
      ∑ x, b x * innerSum (Y x) (Y x) := by
  have ha (i : ι) :
      ∑ j, proj u i j * moment b Y i j = ∑ x, b x * (Y x i * Y x i) := by
    simp only [moment,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    calc
      _ = b x * Y x i * ∑ j, proj u i j * Y x j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [proj_mul,hy]; ring
  simp only [ha,innerSum,mul_sum]
  exact sum_comm

theorem square_price (u : ι → ℝ) (hu : innerSum u u = 1)
    (b : Ω → ℝ) (Y : Ω → ι → ℝ) (hy : ∀ x, innerSum u (Y x) = 0) (a : ℝ) :
    2*a*(∑ x, b x * innerSum (Y x) (Y x))-((Fintype.card ι:ℝ)-1)*a^2 ≤
      quad b Y 2 := by
  rw [quad_two,← proj_inner u b Y hy,← proj_size u hu]
  simp only [mul_sum,sum_mul,← sum_sub_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    linarith only [sq_nonneg (moment b Y i j - a * proj u i j)]

end Projection

def coeff (b f : Ω → ℝ) (k j : ℕ) (x : Ω) := b x * f x ^ (k-j)

lemma equal_zero (b : Ω → ℝ) (Y : Ω → ι → ℝ) :
    quad b Y 0 = (∑ x, b x)^2 := by
  simp only [quad,Fintype.sum_prod_type,pow_zero,mul_one,pow_two,sum_mul_sum]

lemma expand (b f : Ω → ℝ) (Y : Ω → ι → ℝ) (k : ℕ) :
    (∑ a : Ω × Ω, b a.1 * b a.2 *
      (innerSum (Y a.1) (Y a.2) + f a.1 * f a.2)^k) =
    ∑ j ∈ range (k+1), quad (coeff b f k j) Y j * (k.choose j:ℝ) := by
  simp only [add_pow,mul_sum,quad,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by
    unfold coeff
    rw [mul_pow]
    ring

lemma retain_two (b f : Ω → ℝ) (Y : Ω → ι → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (∑ x, b x * f x^k)^2 +
      quad (coeff b f k 2) Y 2 * (k.choose 2:ℝ) ≤
    ∑ a : Ω × Ω, b a.1 * b a.2 *
      (innerSum (Y a.1) (Y a.2) + f a.1 * f a.2)^k := by
  rw [expand]
  have h : ({0,2} : Finset ℕ) ⊆ range (k+1) := by
    intro i hi
    simp at hi
    rw [mem_range]; omega
  have hn (j : ℕ) (_ : j ∈ range (k+1)) (_ : j ∉ ({0,2} : Finset ℕ)) :
      0 ≤ quad (coeff b f k j) Y j * (k.choose j:ℝ) :=
    mul_nonneg (quad_nonneg ..) (Nat.cast_nonneg _)
  have hh := sum_le_sum_of_subset_of_nonneg h hn
  rw [sum_insert (by decide : 0 ∉ ({2} : Finset ℕ)),sum_singleton,equal_zero] at hh
  simpa only [Nat.choose_zero_right,Nat.cast_one,mul_one,coeff,Nat.sub_zero] using hh

theorem tangent [DecidableEq ι] (u : ι → ℝ) (hu : innerSum u u = 1)
    (b f : Ω → ℝ) (Y : Ω → ι → ℝ) (hy : ∀ x, innerSum u (Y x) = 0)
    {k : ℕ} (hk : 2 ≤ k) (c a : ℝ) :
    2*c*(∑ x, b x * f x^k)-c^2 +
    (2*a*(∑ x, b x * f x^(k-2) * innerSum (Y x) (Y x))-((Fintype.card ι:ℝ)-1)*a^2)
      * (k.choose 2:ℝ) ≤
    ∑ z : Ω × Ω, b z.1 * b z.2 *
      (innerSum (Y z.1) (Y z.2) + f z.1 * f z.2)^k := by
  apply le_trans _ (retain_two b f Y hk)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (square_price u hu (coeff b f k 2) Y hy a) (Nat.cast_nonneg _))
  linarith only [sq_nonneg ((∑ x, b x * f x^k)-c)]

def centered (u y : ι → ℝ) (f : ℝ) (i : ι) := u i * (y i-f)

def score (u y : ι → ℝ) := ∑ i, u i ^ 2 * y i

lemma centered_orthogonal (u y : ι → ℝ) (hu : innerSum u u = 1) :
    innerSum u (centered u y (score u y)) = 0 := by
  have h (i : ι) : u i * centered u y (score u y) i =
      u i^2 * y i - u i * u i * score u y := by unfold centered; ring
  unfold innerSum
  simp_rw [h]
  rw [sum_sub_distrib,← sum_mul,show ∑ i, u i * u i = 1 from hu,one_mul]
  exact sub_self _

lemma centered_dot (u y z : ι → ℝ) (hu : innerSum u u = 1) :
    innerSum (centered u y (score u y)) (centered u z (score u z)) +
      score u y * score u z = score u (fun i => y i * z i) := by
  have h (i : ι) :
      centered u y (score u y) i * centered u z (score u z) i =
        u i ^ 2 * (y i * z i) - u i ^ 2 * y i * score u z -
        u i ^ 2 * z i * score u y + u i * u i * (score u y * score u z) := by
    unfold centered; ring
  unfold innerSum
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,
    show ∑ i, u i * u i = 1 from hu]
  unfold score
  ring

lemma centered_norm (u y : ι → ℝ) (hu : innerSum u u = 1)
    (hy : ∀ i, y i * y i = y i) :
    innerSum (centered u y (score u y)) (centered u y (score u y)) =
      (1-score u y) * score u y := by
  have h := centered_dot u y y hu
  simp_rw [hy] at h
  linarith

theorem bits [DecidableEq ι] (u : ι → ℝ) (hu : innerSum u u = 1)
    (b : Ω → ℝ) (Y : Ω → ι → ℝ) (hy : ∀ x i, Y x i * Y x i = Y x i)
    {k : ℕ} (hk : 2 ≤ k) (c a : ℝ) :
    2*c*(∑ x, b x * score u (Y x)^k)-c^2 +
    (2*a*(∑ x, b x * ((1-score u (Y x))*score u (Y x)^(k-1)))-
      ((Fintype.card ι:ℝ)-1)*a^2) * (k.choose 2:ℝ) ≤
    ∑ z : Ω × Ω, b z.1 * b z.2 *
      score u (fun i => Y z.1 i * Y z.2 i)^k := by
  have h := tangent u hu b (fun x => score u (Y x))
    (fun x => centered u (Y x) (score u (Y x)))
    (fun x => centered_orthogonal u (Y x) hu) hk c a
  have h' (x : Ω) :
      b x * score u (Y x) ^ (k - 2) * ((1 - score u (Y x)) * score u (Y x)) =
      b x * ((1 - score u (Y x)) * score u (Y x) ^ (k - 1)) := by
    rw [show k-1 = k-2+1 by omega,pow_succ]; ring
  simp only [fun x => centered_norm u (Y x) hu (hy x),
    fun x y => centered_dot u (Y x) (Y y) hu,h'] at h
  exact h

theorem weights [DecidableEq ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (b : Ω → ℝ) (Y : Ω → ι → ℝ) (hy : ∀ x i, Y x i * Y x i = Y x i)
    {k : ℕ} (hk : 2 ≤ k) (c a : ℝ) :
    2*c*(∑ x, b x * (∑ i, w i * Y x i)^k)-c^2 +
    (2*a*(∑ x, b x * ((1-∑ i, w i * Y x i)*(∑ i, w i * Y x i)^(k-1)))-
      ((Fintype.card ι:ℝ)-1)*a^2) * (k.choose 2:ℝ) ≤
    ∑ z : Ω × Ω, b z.1 * b z.2 *
      (∑ i, w i * (Y z.1 i * Y z.2 i))^k := by
  have hu : innerSum (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)) = 1 := by
    simpa only [innerSum,← sq,Real.sq_sqrt (hw _)] using hw'
  simpa only [score,Real.sq_sqrt (hw _)] using
    bits (fun i => Real.sqrt (w i)) hu b Y hy hk c a

/-- A lower-dimensional test may use the same charge as a
larger-dimensional one, for any signed tangent coordinate. -/
lemma weaken_cost {n N : ℕ} (hn : n ≤ N) (a t : ℝ) :
    t-((N:ℝ)-1)*a^2 ≤ t-((n:ℝ)-1)*a^2 := by
  gcongr

/-- Each extra column outside the reference dimension costs at most
the stated per-column charge. -/
lemma charge_increment {n a b : ℕ} (ha : a ≤ n) (hb : n ≤ b)
    {d f : ℝ} (hf : 0 ≤ f) :
    ((b:ℝ)-a) * min 0 (d-f) ≤
      ((n:ℝ)-a) * d - (max ((n:ℝ)-15) 0 - max ((a:ℝ)-15) 0) * f := by
  have h₁ : (a:ℝ) ≤ n := Nat.cast_le.mpr ha
  have h₂ : (n:ℝ) ≤ b := Nat.cast_le.mpr hb
  have h₃ : max ((n:ℝ)-15) 0 - max ((a:ℝ)-15) 0 ≤ (n:ℝ)-a := by
    rw [sub_le_iff_le_add,max_le_iff]
    constructor
    · linarith only [le_max_left ((a:ℝ)-15) 0]
    · linarith only [h₁,le_max_right ((a:ℝ)-15) 0]
  have u := mul_le_mul_of_nonneg_right h₃ hf
  have v := mul_le_mul_of_nonneg_left (min_le_right (0:ℝ) (d-f)) (sub_nonneg.mpr h₁)
  have z := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₂) (min_le_left 0 (d-f))
  linarith only [u,v,z]

end Frankl.RowPower
