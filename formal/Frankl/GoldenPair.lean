module
public import Frankl.GoldenRemainder
public import Frankl.SignalMean

/-!
# A quantitative two-variable binary entropy inequality

This file uses the Gram series, keeps an arbitrary finite collection
of squares, then gives a two-term stability estimate and its average.
-/
@[expose] public section
noncomputable section
namespace Frankl.Golden
open Set Real SevenRolle SignalGram

def correction (x : ℝ) := x*(1-x)*(x-r)^2
def main (x y : ℝ) := (1+r)/2*(x*binEntropy y+y*binEntropy x)
def cost (x y : ℝ) := coeff/2*(y*correction x+x*correction y)
def term (x y : ℝ) (n : ℕ) := weight n * (x^(n+1)-y^(n+1))^2

theorem squares {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => (x*y)^2*term x y n)
      (y^2*deficit x x-2*y*x*deficit x y+x^2*deficit y y) := by
  apply ((((gram hx hx).mul_left (y^2)).sub
    ((gram hx hy).mul_left (2*y*x))).add ((gram hy hy).mul_left (x^2))).congr_fun
  intro n
  simp only [term,pow_succ]
  ring

theorem finite_squares {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (s : Finset ℕ) :
    main x y + cost x y + x*y/2 * ∑ n ∈ s, term x y n ≤ binEntropy (x*y) := by
  rcases hx.1.eq_or_lt with l|l
  · simp [← l,main,cost,correction]
  rcases hy.1.eq_or_lt with h|h
  · simp [← h,main,cost,correction]
  have v := squares hx hy
  have w := v.summable.sum_le_tsum s (by
    intro n _
    unfold term weight
    positivity)
  rw [v.tsum_eq,← Finset.mul_sum] at w
  have a := mul_le_mul_of_nonneg_left (remainder hx) (sq_nonneg y)
  have b := mul_le_mul_of_nonneg_left (remainder hy) (sq_nonneg x)
  apply le_of_mul_le_mul_left _ (show 0 < 2*x*y by positivity)
  unfold main cost correction
  simp only [F,δ,SignalChain.diagonal,deficit,mass] at a b w
  linarith only [a,b,w]

theorem pair_bound {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    main x y + cost x y + x*y*(x-y)^2/4 ≤ binEntropy (x*y) := by
  have h := finite_squares hx hy {0}
  simp only [Finset.sum_singleton,term,weight,Nat.cast_zero,zero_add,pow_one] at h
  linarith only [h]

lemma correction_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ correction x :=
  mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sq_nonneg _)

lemma cost_nonneg {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ cost x y :=
  mul_nonneg (by unfold coeff; norm_num) (add_nonneg (mul_nonneg hy.1 (correction_nonneg hx))
    (mul_nonneg hx.1 (correction_nonneg hy)))

theorem chase_lovett {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (1+√5)/4*(x*binEntropy y+y*binEntropy x) ≤ binEntropy (x*y) := by
  have v := pair_bound hx hy
  have a := mul_nonneg (mul_nonneg hx.1 hy.1) (sq_nonneg (x-y))
  unfold main r at v
  linarith only [v,a,cost_nonneg hx hy]

theorem pair_coefficient_upper {c : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      main x y + c/2*(y*correction x+x*correction y) + x*y*(x-y)^2/4 ≤ binEntropy (x*y)) :
    c < 0.891549285189268903 := by
  apply coefficient_upper
  intro x hx
  have a := h x hx x hx
  rw [formula]
  unfold main correction at a
  unfold mass
  linarith only [a]

theorem equality {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    binEntropy (x*y) = main x y ↔
      x=0 ∨ y=0 ∨ (x=y ∧ (x=r ∨ x=1)) := by
  constructor
  · intro e
    rcases hx.1.eq_or_lt with z|a
    · exact Or.inl z.symm
    rcases hy.1.eq_or_lt with z|b
    · exact Or.inr (Or.inl z.symm)
    have h := pair_bound hx hy
    have k : x=y := by
      by_contra t
      have v := mul_pos (mul_pos a b) (sq_pos_of_ne_zero (sub_ne_zero.mpr t))
      linarith only [h,e,v,cost_nonneg hx hy]
    refine Or.inr (Or.inr ⟨k,?_⟩)
    subst y
    by_cases l : x=r
    · exact Or.inl l
    rcases hx.2.eq_or_lt with w|w
    · exact Or.inr w
    have p : 0 < correction x := mul_pos (mul_pos a (sub_pos.mpr w))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr l))
    have z : 0 < cost x x := by unfold cost coeff; positivity
    exfalso
    linarith only [z,h,e]
  · rintro (z|z|⟨k,z|z⟩)
    · simp [z,main]
    · simp [z,main]
    · rw [← k,z]
      have u := at_root.1
      rw [formula] at u
      unfold main
      linarith only [u]
    · simp [← k,z,main]

def admissible : Set ℝ := {c | ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    main x y + c/2*(y*correction x+x*correction y) + x*y*(x-y)^2/4 ≤ binEntropy (x*y)}

theorem best_interval : sSup admissible ∈
    Ico (0.891549285189268902:ℝ) 0.891549285189268903 := by
  have e : coeff ∈ admissible := fun _ hx _ hy => pair_bound hx hy
  have k : ∀ c ∈ admissible, c ≤ value := by
    intro c hc
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨location.1.le,(location.2.trans root_range.2).le⟩
    have v := hc t ht t ht
    apply (le_div_iff₀ pos_mass).mpr
    rw [formula]
    unfold main correction at v
    unfold mass
    linarith only [v]
  have p := csSup_le (show admissible.Nonempty from ⟨_,e⟩) k
  exact ⟨le_csSup (show BddAbove admissible from ⟨value,fun _ h => k _ h⟩) e,
    by linarith only [p,value_bounds.2]⟩

open SignalMean
variable {I : Type*} [Fintype I]

def moment (w x : I → ℝ) (n : ℕ) := E w fun i => x i^n

theorem average {w x : I → ℝ} (hw : Law w) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    (1+r)*E w x*E w (fun i => binEntropy (x i)) +
      coeff*E w x*E w (fun i => correction (x i)) +
      (E w x*moment w x 3-(moment w x 2)^2)/2 ≤
    pair w (fun i j => binEntropy (x i*x j)) := by
  have z := pair_mono hw fun i j => pair_bound (hx i) (hx j)
  have e : (fun i j => x i*x j*(x i-x j)^2/4) =
      (fun i j => (1/4:ℝ)*(x i^3*x j + x i*x j^3 + (-2)*(x i^2*x j^2))) := by
    funext i j
    ring
  rw [SignalMean.pair_add,SignalMean.pair_add,e] at z
  have flip (f : I → ℝ) : pair w (fun i j => x j*f i) = E w f*E w x := by
    simp_rw [show ∀ i j, x j*f i=f i*x j from fun i j => mul_comm _ _]
    exact SignalMean.pair_mul w f x
  simp only [main,cost,pair_const,flip,SignalMean.pair_add,SignalMean.pair_mul] at z
  unfold moment
  linarith only [z]

end Frankl.Golden
