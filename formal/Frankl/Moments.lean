module

public import Frankl.Wide
public import Frankl.Branches

/-!
# The uncentered second moment of the output

All three choices of the linear coefficient in the column proof start
from actual binary columns with common marginal p on a finite space.
-/

@[expose] public section
noncomputable section
namespace Frankl.Moments
open Finset Frankl.Distances

variable {ι Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → ι → ℝ} {p : ℝ}

def union (X : Ω → ι → ℝ) (z : Ω × Ω) (i : ι) :=
  1-(1-X z.1 i)*(1-X z.2 i)

def avg (s : Finset ι) (w : ι → ℝ) (μ : Ω → ℝ) (X : Ω → ι → ℝ) :=
  ∑ a, μ a * (∑ i ∈ s, w i * X a i)^2

def value (s : Finset ι) (w : ι → ℝ) (μ : Ω → ℝ) (X : Ω → ι → ℝ) :=
  avg s w (fun z : Ω × Ω => μ z.1*μ z.2) (union X)

lemma translate (s : Finset ι) (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 1)
    (a b : ι → ι → ℝ) (k t : ℝ) :
    energy w (fun i j => a i j - k*b i j + t) s =
      energy w a s - k*energy w b s + t := by
  have aux (i : ι) :
      row w (fun i j => a i j - k*b i j + t) s i =
        row w a s i - k*row w b s i + t := by
    unfold row
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,hw,one_mul]
    rw [mul_sum]
    exact congrArg (fun x => (∑ j ∈ s, w j*a i j)-x+t)
      (sum_congr rfl fun j _ => by ring)
  unfold energy
  simp only [aux,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,hw,one_mul]
  rw [mul_sum]
  exact congrArg (fun x => (∑ i ∈ s, w i*row w a s i)-x+t)
    (sum_congr rfl fun i _ => by ring)

lemma input (h : Columns μ X p) (s : Finset ι) (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    avg s w μ X = p - energy w (dist μ X) s := by
  have aux (i j : ι) : ∑ a, μ a*(X a i * X a j) = p - dist μ X i j := by
    rw [← h.freq i]
    unfold Distances.dist
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hm := translate s w hw (fun _ _ => 0) (dist μ X) 1 p
  have hz : energy w (fun _ _ => 0) s = 0 := by simp [energy,row]
  simp only [hz,one_mul,zero_sub,neg_add_eq_sub] at hm
  unfold avg
  rw [adjoint_square]
  simpa only [aux] using hm

lemma product (h : Columns μ X p) (c : ℝ) (i j : ι) :
    ∑ z : Ω × Ω, μ z.1*μ z.2*(union X z i * union X z j) =
      dist μ X i j*(dist μ X i j-c) - (2-2*p-c)*dist μ X i j + p*(2-p) := by
  let y (k : ι) (a : Ω) := 1-X a k
  let r (a : Ω) := y i a*y j a
  let u (z : Ω × Ω) := μ z.1*μ z.2
  have tot : ∑ z, u z = 1 := by
    simp only [u,Fintype.sum_prod_type,← mul_sum,h.prob,mul_one]
  have absent (k : ι) : ∑ a, μ a*y k a = 1-p := by
    simp only [y,mul_sub,mul_one,sum_sub_distrib,h.prob,h.freq]
  have joint : ∑ a, μ a*r a = 1-p - dist μ X i j := by
    rw [← absent j]
    unfold Distances.dist
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold r y; ring
  calc
    _ = ∑ z : Ω × Ω, (u z - u z*(y i z.1*y i z.2) -
          u z*(y j z.1*y j z.2) + u z*(r z.1*r z.2)) :=
      sum_congr rfl fun _ _ => by unfold union r u y; ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,tot]
      unfold u
      rw [iid_mult μ (y i),iid_mult μ (y j),iid_mult μ r,absent,absent,joint]
      ring

theorem reduce (h : Columns μ X p) (c : ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 1)
    (hb : 2*energy w (fun i j => dist μ X i j*(dist μ X i j-c)) s ≤ p*(p-c)) :
    value s w μ X ≤ (3*p^2+c*p)/2+(2-2*p-c)*avg s w μ X := by
  unfold value avg
  rw [adjoint_square]
  simp_rw [product h c]
  rw [translate s w hw (fun i j => dist μ X i j*(dist μ X i j-c)) (dist μ X)
        (2-2*p-c) (p*(2-p))]
  have hi := input h s w hw
  unfold avg at hi
  rw [hi]
  linarith only [hb]

variable [DecidableEq ι]

theorem high (h : Columns μ X p) (hp : 2/5 ≤ p) (hu : p < 1)
    (s : Finset ι) (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1) :
    value s w μ X ≤ p*(p+1)/2 + avg s w μ X := by
  have hc := column_bound h hp hu s w hn
  rw [hw,one_pow,mul_one] at hc
  have hl : p*(3*p-1) = p*(p-(1-2*p)) := by ring
  rw [hl] at hc
  linarith only [reduce h (1-2*p) s w hw hc]

theorem middle (h : Columns μ X p) (hp : 17/50 ≤ p) (hu : p ≤ 2/5)
    (s : Finset ι) (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1) :
    value s w μ X ≤ 45/100*p^2+525/1000*p+(95/100+p/10)*avg s w μ X := by
  have hc := Wide.column_bound h hp hu s w hn
  rw [hw,one_pow,mul_one] at hc
  have hb := reduce h (Wide.charge p) s w hw hc
  unfold Wide.charge at hb
  linarith only [hb]

omit [DecidableEq ι] in
theorem crude (h : Columns μ X p)
    (s : Finset ι) (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i) (hw : ∑ i ∈ s, w i = 1) :
    value s w μ X ≤ 2*p^2+(2-3*p)*avg s w μ X := by
  have bound : 2*energy w (fun i j => dist μ X i j*(dist μ X i j-p)) s ≤ p*(p-p) := by
    rw [sub_self,mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    apply sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hn i)
    apply sum_nonpos
    intro j _
    apply mul_nonpos_of_nonneg_of_nonpos (hn j)
    apply mul_nonpos_of_nonneg_of_nonpos
    · apply sum_nonneg
      intro a _
      apply mul_nonneg (h.nn a)
      rcases h.bit a i with hi|hi <;> rcases h.bit a j with hj|hj <;> norm_num [hi,hj]
    · apply sub_nonpos.mpr
      rw [← h.freq i]
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (h.nn a)
      rcases h.bit a i with hi|hi <;> rcases h.bit a j with hj|hj <;> norm_num [hi,hj]
  linarith only [reduce h p s w hw bound]

end Frankl.Moments
