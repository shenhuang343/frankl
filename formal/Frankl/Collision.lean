module

public import Frankl.Finite

/-!
# Conditional entropy budgets and collisions of sampled rows

The entropy input is an explicit hypothesis. These lemmas check algebra
of conditioning, a scalar moment estimate, the squared-mass inequality
and the passage to a size-to-column ratio.
-/

@[expose] public section
noncomputable section

namespace Frankl.Collision
open Finset
open Frankl.Finite (K b base rho)

def α : ℝ := 701604297 / 1735355000

theorem labelled_budget {t M U V P : ℝ} (ht : 0 < t) (hp : t * P = base)
    (score : rho * (t*M) ≤
      (3/2*t*(1-t)*M + t^2*V) - t*M + b*((2*t*(1-t)*M + t^2*U) - t*M)) :
    (α/K) * (b*(M-U) + (M-V)) ≤ (P-α) * M := by
  have hP : 0 < P := by
    have : 0 < t * P := by rw [hp]; unfold base; norm_num
    exact pos_of_mul_pos_right this ht.le
  have small : rho * M ≤ K*(1-t)*M - t * (b*(M-U)+(M-V)) := by
    apply le_of_mul_le_mul_left _ ht
    unfold Frankl.Finite.K
    linarith only [score]
  have h := mul_le_mul_of_nonneg_left small hP.le
  have h₁ := congrArg (fun x => x*M) hp
  have h₂ := congrArg (fun x => x*U) hp
  have h₃ := congrArg (fun x => x*V) hp
  simp only [α, K, b, base, rho] at h h₁ h₂ h₃ ⊢
  linarith only [h,h₁,h₂,h₃]

/-- First condition on both the old label and the observed trace.
The hypotheses refer to the entropy budget for this finer label. -/
theorem projection_budget {L M X W P H U V : ℝ}
    (hH : 0 ≤ H) (hM : H ≤ M) (hX : M-X ≤ H)
    (ordinary : U ≤ L-W) (cross : V ≤ (H+L-W)/2)
    (budget : (α/K) * (b*(H-U) + (H-V)) ≤ (P-α)*H) :
    W-X ≤ L-M + max (P-α) 0 / α * M := by
  have h : (P-α)*H ≤ max (P-α) 0 * M :=
    mul_le_mul (le_max_left _ _) hM hH (le_max_right _ _)
  apply le_of_mul_le_mul_left _ (show 0 < α by unfold α; norm_num)
  rw [mul_add, ← mul_assoc α (_ / α), mul_div_cancel₀ _ (by unfold α; norm_num)]
  simp only [α, K, b] at h budget ⊢
  linarith only [hX,ordinary,cross,budget,h]

/-- Interpreting the omission-weighted expectation on the retained rows. -/
theorem bias_variance {P A d V : ℝ} (cap : A ≤ 1/2)
    (hV : 0 ≤ V) (hd : 0 ≤ d)
    (omitted : -d ≤ (A-P)*(1-A)-V) :
    P ≤ A+2*d ∧ V ≤ (A-P)*(1-A)+d := by
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ P-A-2*d by linarith) (show 0 ≤ 1/2-A by linarith)]
  · linarith

theorem second_moment {A c d v : ℝ}
    (score : -d ≤ (1-c)*(A-c)-v) :
    v ≤ (1-c)*(A-c)+d := by linarith

/-- Mixing an event of mass v on which the predicted absence is one
with the ordinary binary product comparison off the event. -/
theorem atom_mix {φ v e q z h : ℝ}
    (hcomp : q = v+(1-v)*z)
    (hs : φ*z*e ≤ h) :
    (2*v+φ*(q-v))*((1-v)*e) ≤ 2*v*(1-v)*e + (1-v)^2*h := by
  rw [hcomp]
  have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg (1-v))
  linarith only [hh]

/-- The mixed comparison is strict above the stated mass threshold. -/
theorem atom_margin {φ r v q : ℝ}
    (hφ : φ < 2) (hr : (2-φ)*r = 1 - φ*(1-α))
    (hv : r < v) (hq : 1-α ≤ q) (hf : 0 ≤ φ) :
    1 < 2*v + φ*(q-v) := by
  linarith only [hr, mul_pos (sub_pos.mpr hφ) (sub_pos.mpr hv),
    mul_le_mul_of_nonneg_left hq hf]

variable {ι : Type*} [Fintype ι]

/-- No two distinct masses can sum to more than r, and the total is
at most 2r. The bound on collision probability is sharp for this input. -/
theorem squares (a : ι → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hn : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ r)
    (pair : ∀ i j, i ≠ j → a i + a j ≤ r)
    (total : ∑ i, a i ≤ 2*r) :
    ∑ i, (a i)^2 ≤ r^2 := by
  classical
  by_cases h : ∀ i, a i ≤ r/2
  · calc
      _ ≤ ∑ i, (r/2) * a i := sum_le_sum fun i _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (h i) (hn i)
      _ = r/2 * ∑ i, a i := (mul_sum _ _ _).symm
      _ ≤ r/2 * (2*r) := mul_le_mul_of_nonneg_left total (by linarith)
      _ = _ := by ring
  push Not at h
  obtain ⟨i,hi⟩ := h
  have ui : i ∈ (univ : Finset ι) := mem_univ i
  have hh : ∑ j ∈ univ.erase i, a j ≤ 2*r-a i := by
    rw [le_sub_iff_add_le,sum_erase_add _ a ui]
    exact total
  have hz := sub_nonneg.mpr (hb i)
  rw [← sum_erase_add _ (fun j => (a j)^2) ui]
  have he : ∑ j ∈ univ.erase i, (a j)^2 ≤ (r-a i)*(2*r-a i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh hz)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith [pair j i (mem_erase.mp hj).1]) (hn j)
  linarith only [he,mul_nonneg (show 0 ≤ 2*a i-r by linarith) hz]

/-- Transform a frequency bound after deleting the top and all
largest avoiders into a linear bound on the size-to-column ratio. -/
theorem ratio_tangent {p c : ℝ} (hp : p < 1/2) (hc : c < 1/2) :
    1 + 1/(1-2*c) + 2*(p-c)/(1-2*c)^2 ≤ 1 + 1/(1-2*p) := by
  have hp' : 0 < 1-2*p := by linarith
  have hc' : 0 < 1-2*c := by linarith
  field_simp
  nlinarith [sq_nonneg (p-c)]

/-- The fine-label experiment gives a lower bound for the conditional
entropy of the two input traces in the original unmarked experiment.
The letter R denotes (sum of the forecast product entropies) - X. -/
theorem posterior_budget {M L X R W x0 H U V U0 A η : ℝ}
    (deficit : L - M ≤ η) (hX : x0 ≤ X) (loss : X-x0 ≤ η)
    (fine : H = M-x0) (hU : U ≤ L-W) (hV : V ≤ (H+L-W)/2)
    (score : b*(H-U) + (H-V) ≤ K*η)
    (orig : U0 ≤ L) (chain : A = 2*x0+U-U0) (union : X+R ≤ W) :
    X+R ≤ A+5*η := by
  simp only [K,b] at score
  linarith

/-- Two clipped terms, one for each row. The inputs are the sums over
a common list, including any error caused by identifying near matches. -/
theorem return_budget {X R A η C₁ C₂ M₁ M₂ d P D₁ D₂ h : ℝ}
    (lower : X+R ≤ A+5*η)
    (upper : A ≤ X-R-C₁-C₂+h)
    (cost₁ : M₁-d*D₁ ≤ C₁) (cost₂ : M₂-d*D₂ ≤ C₂)
    (clip₁ : P ≤ R+M₁) (clip₂ : P ≤ R+M₂) :
    2*P ≤ d*(D₁+D₂)+h+5*η := by
  linarith

/-- For a large ordinary union, one of the crossed unions must have
large score for each input arm. -/
theorem crossing {β : Type*} [Lattice β] {f : β → ℝ} (hm : Monotone f)
    (hs : Frankl.Finite.submodular f) {x y r s : β} {c e : ℝ}
    (same : x ⊔ y = r ⊔ s) (small : c-e ≤ f x) (he : 0 ≤ e)
    (large : c+5*e < f (x ⊔ y)) :
    c+e < f (x ⊔ r) ∨ c+e < f (x ⊔ s) := by
  have h := Frankl.Finite.one_arm hm hs (show x ≤ r ⊔ s by rw [← same]; exact le_sup_left)
  rw [← same] at h
  by_contra! hn
  linarith

def weight : ℝ := 1 - (123628/1000000)/(13507492448/100000000000)
def gain (r : ℝ) := α*(1-r^2+weight*(31/50)/(2*K))

theorem combine_gains {r R D E : ℝ} (ordinary : 1-r^2 ≤ D)
    (cross : (1-r^2 + weight*(31/50))/2 ≤ E)
    (bound : (α/K)*(b*D+E) ≤ R) : gain r ≤ R := by
  norm_num [gain,α,K,b] at bound ⊢
  linarith

/-- Exact comparisons, for the positive root of z^2 = z+1. -/
theorem constants {φ r : ℝ} (h : 0 < φ) (eq : φ^2 = φ+1)
    (hr : (2-φ)*r = 1-φ*(1-α)) :
    0 < r ∧ r < 94609/1000000 ∧
    40833/100000 < gain r ∧ 222925/10000 < 2*gain r/(1-2*α)^2 := by
  have low : 1618033988/1000000000 < φ := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) h.le]
  have top : φ < 161803399/100000000 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) h.le]
  have hh : 0 < 2-φ := by linarith
  unfold α at hr
  have hp : 0 < r := by
    apply pos_of_mul_pos_right _ hh.le
    linarith
  have hlt : r < 94609/1000000 := by
    apply lt_of_mul_lt_mul_left _ hh.le
    linarith
  have hsq : r^2 < (94609/1000000:ℝ)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt) hp]
  refine ⟨hp,hlt,?_,?_⟩
  all_goals
    norm_num [gain,weight,α,K,b]
    linarith only [hsq]

end Frankl.Collision
