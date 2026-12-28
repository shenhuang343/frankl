module
public import Frankl.Information
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff

/-!
# Reusing low-entropy bounds under a common target

For a fixed ordering and a fixed output exponent, any subset may
use the joint output estimate. All omitted positions retain their
direct contributions. The joint hypothesis below must hold for
every subset and simultaneous local choice.
-/
@[expose] public section
noncomputable section
namespace Frankl.SuffixFeedback
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D f g : ι → ℝ} {pay : ι → ℝ → Prop} {U : ℝ}

def Joint (D : ι → ℝ) (pay : ι → ℝ → Prop) (U : ℝ) : Prop :=
  ∀ (C : Finset ι) (f : ι → ℝ), (∀ i ∈ C, pay i (f i)) →
    (∑ i, if i ∈ C then f i else D i) ≤ U

def Valid (D : ι → ℝ) (pay : ι → ℝ → Prop) (f : ι → ℝ) : Prop :=
  ∀ i, f i ≤ D i ∨ pay i (f i)

omit [DecidableEq ι] [Fintype ι] in
lemma better (hf : Valid D pay f) (hg : Valid D pay g) :
    Valid D pay (fun i => max (f i) (g i)) := by
  intro i
  rcases le_total (f i) (g i) with h|h
  · simpa only [max_eq_right h] using hg i
  · simpa only [max_eq_left h] using hf i

omit [DecidableEq ι] [Fintype ι] in
lemma trial (h : ∀ i, D i < f i → pay i (f i)) : Valid D pay f := by
  intro i
  rcases le_or_gt (f i) (D i) with e|e
  · exact Or.inl e
  · exact Or.inr (h i e)

theorem sum_le (hj : Joint D pay U) (hf : Valid D pay f) : ∑ i, f i ≤ U := by
  let C := univ.filter (fun i => D i < f i)
  have h : ∀ i ∈ C, pay i (f i) := fun i hi =>
    (hf i).resolve_left (not_le.mpr (mem_filter.mp hi).2)
  refine le_trans ?_ (hj C f h)
  refine sum_le_sum fun i hi => ?_
  by_cases hx : i ∈ C
  · simp [hx]
  · have hn : ¬D i < f i := fun hlt => hx (mem_filter.mpr ⟨hi,hlt⟩)
    simpa only [ite_eq_right hx] using (le_of_not_gt hn)

omit [Fintype ι] in
lemma direct (hf : Valid D pay f) (j : ι) :
    Valid D pay (fun i => f i + if i=j then D j-f j else 0) := by
  intro i
  by_cases h : i=j
  · left
    simp [h]
  · simpa only [ite_eq_right h,add_zero] using hf i

/-- No term from the joint estimate is required at j. -/
theorem omit_one (hj : Joint D pay U) (hf : Valid D pay f) (j : ι) :
    D j ≤ U - (∑ i, f i) + f j := by
  have h := sum_le hj (direct hf j)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ j)] at h
  linarith only [h]

theorem ceiling {M z w b a T : ℝ} (hj : Joint D pay U) (hf : Valid D pay f)
    (j : ι) (ht : U+a ≤ T) (hs : 0 < M*z) (hl : w+M*z*b ≤ D j) :
    b ≤ (T-a-(∑ i, f i)+f j-w)/(M*z) := by
  rw [le_div_iff₀ hs,mul_comm]
  linarith only [omit_one hj hf j,ht,hl]

theorem exclude {base x : ℝ} (hj : Joint D pay U) (hf : Valid D pay f)
    (h : x < base+∑ i, f i) : x < base+U := by
  exact h.trans_le (add_le_add_right (sum_le hj hf) _)

omit [DecidableEq ι] in
lemma dimension {A : Finset ι} {b t : ι → ℝ} {H cap : ℝ}
    (hH : H ≤ ∑ i, b i) (hcap : ∀ i, b i ≤ cap) (ht : ∀ i ∈ A, b i ≤ t i) :
    H ≤ ((Fintype.card ι:ℝ)-A.card)*cap + ∑ i ∈ A, t i := by
  classical
  have sub : A ⊆ univ := subset_univ _
  have h₁ := sum_le_sum (s:=univ \ A) fun i _ => hcap i
  have h₂ := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
    card_univ] at h₁
  exact hH.trans ((sum_sdiff sub).symm.le.trans (add_le_add h₁ h₂))

lemma lower_dimension {H cap low n r k : ℝ} (hc : 0 ≤ cap)
    (h : H ≤ (n-r)*cap+low) (ht : (k-r)*cap+low < H) : k < n := by
  by_contra! hx
  linarith only [h,ht,mul_le_mul_of_nonneg_right hx hc]

lemma extra_fee {m M n a b k c f : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hc : 0 ≤ c) (ha : a ≤ k) (hk : k ≤ n) (hb : n ≤ b) :
    (b-a)*min 0 (c-M*f)+(k-a)*max 0 (c-M*f) ≤ (n-a)*(M/m*c-M*f) := by
  have h := le_mul_of_one_le_left hc ((one_le_div hm).mpr hM)
  have e : c-M*f ≤ M/m*c-M*f := sub_le_sub h le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (ha.trans hk)))
  rcases le_total 0 (c-M*f) with hp|hp
  · rw [min_eq_left hp,max_eq_right hp,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk]) hp
  · rw [min_eq_right hp,max_eq_left hp,mul_zero,add_zero]
    exact mul_le_mul_of_nonpos_right (by linarith only [hb]) hp

lemma signed_cell {l u w ρ : ℝ} (hw : l ≤ w) (hu : w ≤ u) :
    ρ*(if ρ < 0 then u else l) ≤ ρ*w := by
  split
  next h => exact mul_le_mul_of_nonpos_left hu h.le
  next h => exact mul_le_mul_of_nonneg_left hw (le_of_not_gt h)

end Frankl.SuffixFeedback
