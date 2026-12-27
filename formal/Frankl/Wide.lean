module

public import Frankl.Distances

/-!
# The three-column estimate below 2/5

The diameter argument is valid with a different linear term and
a different cutoff. The shift of the polynomial at 37/100 keeps
the only cubic comparison small.
-/

@[expose] public section
noncomputable section
namespace Frankl.Wide
open Finset Frankl.Distances

def charge (p : ℝ) := 21/20*(1-2*p)
def test (p x : ℝ) := x*(x-charge p)
def boundary (p : ℝ) := charge p+(p-charge p)/(2*(1-p))

lemma parameters {p : ℝ} (hp : 17/50 ≤ p) (hu : p ≤ 2/5) :
    0 < charge p ∧ charge p < boundary p ∧ boundary p < p := by
  have hb : 0 < p-charge p := by unfold charge; linarith
  have hx : 1 < 2*(1-p) := by linarith
  have hh : 0 < 2*(1-p) := by linarith
  refine ⟨by unfold charge; linarith, ?_, ?_⟩
  · exact lt_add_of_pos_right _ (div_pos hb hh)
  · unfold boundary
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hh]
    exact lt_mul_of_one_lt_right hb hx

lemma low_slope {p : ℝ} (hu : p ≤ 2/5) :
    2*(boundary p-charge p)*(p*(1-p)) = test p p := by
  have h : 0 < 1-p := by linarith
  unfold test boundary
  rw [add_sub_cancel_left]
  field_simp

lemma polynomial {p : ℝ} (hp : 17/50 ≤ p) :
    0 < 18688*p^3 - 11316*p^2 + 680*p + 353 := by
  let x : ℝ := p-37/100
  have h₁ : 0 ≤ (18688*x + 600)*x^2 :=
    mul_nonneg (by unfold x; linarith) (sq_nonneg x)
  have h₂ : 0 ≤ (x-1/100)^2 := sq_nonneg _
  have h₃ : 0 ≤ x^2 := sq_nonneg _
  unfold x at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

lemma first {p : ℝ} (hp : 17/50 ≤ p) (hu : p ≤ 2/5) :
    test p (boundary p) + test p (1-2*boundary p) ≤ test p p := by
  have hd : 0 < 1-p := by linarith
  have hs : 0 ≤ (1-2*p)*(18688*p^3 - 11316*p^2 + 680*p + 353) :=
    mul_nonneg (by linarith) (polynomial hp).le
  unfold test boundary charge
  field_simp
  linarith only [hs]

lemma last {p : ℝ} (hu : p ≤ 2/5) : test p (1-2*p) ≤ 0 := by
  unfold test charge
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

lemma on_segment {p d : ℝ} (hp : 17/50 ≤ p) (hu : p ≤ 2/5)
    (hm : boundary p ≤ d) (hd : d ≤ p) :
    test p d + test p (1-2*d) ≤ test p p := by
  have pos : 0 < p-boundary p := sub_pos.mpr (parameters hp hu).2.2
  have h₁ := mul_le_mul_of_nonneg_left (first hp hu) (sub_nonneg.mpr hd)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) (last hu)
  have h₃ := mul_nonneg pos.le (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hd))
  apply le_of_mul_le_mul_left _ pos
  unfold test at *
  linarith only [h₁,h₂,h₃]

lemma triangle {p d e f : ℝ} (hp : 17/50 ≤ p) (hu : p ≤ 2/5)
    (hd : d ≤ p) (hm : boundary p ≤ d)
    (he : e ≤ d) (hf : f ≤ d) (ht : d ≤ e+f) (hs : d+e+f ≤ 1) :
    test p e + test p f ≤ test p p := by
  have h₁ : test p e + test p f ≤ test p d + test p (e+f-d) := by
    unfold test
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hf)]
  rcases le_total (e+f-d) (charge p) with h|h
  · have hx : 0 ≤ d+p-charge p := by linarith [(parameters hp hu).2.1]
    have h₂ : test p (e+f-d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (sub_nonpos.mpr h)
    unfold test at *
    linarith only [h₁,h₂,mul_nonneg hx (sub_nonneg.mpr hd)]
  · have hx : 0 ≤ (1-2*d)-(e+f-d) := by linarith
    have hy : 0 ≤ (1-2*d)+(e+f-d)-charge p := by linarith
    have h₂ := on_segment hp hu hm hd
    unfold test at *
    linarith only [h₁,h₂,mul_nonneg hx hy]

variable {ι : Type*} [DecidableEq ι]

theorem distance_bound {p : ℝ} (hp : 17/50 ≤ p)
    (hp' : p ≤ 2/5) (d : ι → ι → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0)
    (hn : ∀ i j, 0 ≤ d i j) (hc : ∀ i j, d i j ≤ p)
    (ht : ∀ i j k, d i j ≤ d i k + d j k)
    (hu : ∀ i j k, d i j + d i k + d j k ≤ 1)
    (mean : ∀ s w, (∀ k, 0 ≤ w k) → energy w d s ≤ p*(1-p)*(∑ j ∈ s, w j)^2)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2*energy w (fun i j => test p (d i j)) s ≤ test p p*(∑ j ∈ s, w j)^2 := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|h0
    · simp [h0,energy]
    obtain ⟨⟨i,j⟩,hij,hmax⟩ := (s ×ˢ s).exists_max_image
      (fun pair => d pair.1 pair.2) (h0.product h0)
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have hD (i' j' : ι) (hi' : i' ∈ s) (hj' : j' ∈ s) : d i' j' ≤ d i j :=
      hmax (i',j') (mem_product.mpr ⟨hi',hj'⟩)
    let D := fun u v => test p (d u v)
    let B := test p p
    have hsym (u v : ι) : D u v = D v u := congrArg (test p) (hs u v)
    rcases le_total (boundary p) (d i j) with hlarge|hsmall
    · have hne : i ≠ j := by
        intro heq
        rw [heq,hd] at hlarge
        linarith [(parameters hp hp').1,(parameters hp hp').2.1]
      have hpairs (k : ι) (hk : k ∈ s) : D i k + D j k ≤ B :=
        triangle hp hp' (hc i j) hlarge (hD i k hi hk) (hD j k hj hk)
          (ht i j k) (hu i j k)
      rcases le_total (w i) (w j) with h₁|h₂
      · exact pair_drop s hi hj hne w hw h₁ D hsym hpairs (ih _ (erase_ssubset hi))
      · exact pair_drop s hj hi hne.symm w hw h₂ D hsym
          (fun k hk => (add_comm ..).trans_le (hpairs k hk)) (ih _ (erase_ssubset hj))
    · let r := boundary p-charge p
      have bound : energy w D s ≤ r*energy w d s := by
        unfold energy
        rw [mul_sum]
        apply sum_le_sum
        intro u hu'
        rw [mul_left_comm r]
        apply mul_le_mul_of_nonneg_left _ (hw u)
        unfold row
        rw [mul_sum]
        apply sum_le_sum
        intro v hv'
        rw [mul_left_comm r]
        apply mul_le_mul_of_nonneg_left _ (hw v)
        have ht' : d u v - charge p ≤ r := sub_le_sub_right
          ((hD u v hu' hv').trans hsmall) _
        rw [mul_comm r]
        exact mul_le_mul_of_nonneg_left ht' (hn u v)
      have hr := (sub_nonneg.mpr (parameters hp hp').2.1.le)
      have hb' := (low_slope hp').le
      have h1 := bound.trans (mul_le_mul_of_nonneg_left (mean s w hw) hr)
      have h2 := mul_le_mul_of_nonneg_right hb' (sq_nonneg (∑ i ∈ s, w i))
      change 2*energy w D s ≤ _
      unfold r at h1
      linarith only [h1,h2]

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → ι → ℝ} {p : ℝ}

theorem column_bound (h : Columns μ X p) (hp : 17/50 ≤ p) (hu : p ≤ 2/5)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2*energy w (fun i j => test p (dist μ X i j)) s ≤ test p p*(∑ i ∈ s, w i)^2 := by
  apply distance_bound hp hu (dist μ X) (dist_symm h) _ _ _
    (dist_triangle h) (dist_perimeter h) _ s w hw
  · intro i
    apply sum_eq_zero
    intro a _
    rcases h.bit a i with hi|hi <;> simp [hi]
  · intro i j
    apply sum_nonneg
    intro a _
    apply mul_nonneg (h.nn a)
    rcases h.bit a i with hi|hi <;> rcases h.bit a j with hj|hj <;> norm_num [hi,hj]
  · intro i j
    rw [← h.freq i]
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (h.nn a)
    rcases h.bit a i with hi|hi <;> rcases h.bit a j with hj|hj <;> norm_num [hi,hj]
  · intro t v _
    rw [dist_moment h]
    exact sub_le_self _ (sum_nonneg fun a _ => mul_nonneg (h.nn a) (sq_nonneg _))


end Frankl.Wide
