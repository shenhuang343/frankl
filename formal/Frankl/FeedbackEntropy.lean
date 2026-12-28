module
public import Frankl.SuffixFeedback

/-!
# Feeding tightened entropy ceilings back into the total

Assume a fixed hypothetical upper bound on every simultaneous payment.
The direct price can be substituted at any one slot. This permits
refinement with different weight cells at different slots, even with signed
prices. The final entropy comparison uses the whole vector of ceilings.
-/
@[expose] public section
noncomputable section
namespace Frankl.FeedbackEntropy
open Finset SuffixFeedback

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D f g b y : ι → ℝ} {pay : ι → ℝ → Prop} {U A B : ℝ}

omit [DecidableEq ι] in
/-- A bounded sum of high contributions can be kept separate. -/
lemma total {H P : ℝ} (hH : H ≤ P + ∑ i, b i) (h : ∀ i, b i ≤ y i) :
    H ≤ P + ∑ i, y i :=
  hH.trans (add_le_add le_rfl (sum_le_sum fun i _ => h i))

/-- On the cell containing the true weight, a positive direct slope
    caps the current entropy. The new bound is rounded upwards. -/
theorem one_cell (hj : Joint D pay U) (hf : Valid D pay f) (hB : A+U ≤ B)
    (j : ι) {v M s t budget : ℝ} (hb : b j ≤ y j)
    (ht : B-A-(∑ i, f i)+f j ≤ budget)
    (hs : 0 < M*s) (hl : v+M*s*b j ≤ D j)
    (hu : min (y j) ((budget-v)/(M*s)) ≤ t) :
    b j ≤ t := by
  have h := ceiling (a:=A) (T:=B) hj hf j (by linarith) hs hl
  exact (le_min hb (h.trans (div_le_div_of_nonneg_right
    (sub_le_sub ht le_rfl) hs.le))).trans hu

lemma excluded_cell (hj : Joint D pay U) (hf : Valid D pay f) (hB : A+U ≤ B)
    (j : ι) {v budget : ℝ} (ht : B-A-(∑ i, f i)+f j ≤ budget)
    (hl : v ≤ D j) (h : budget < v) : False := by
  linarith only [omit_one hj hf j, hB, ht, hl, h]

/-- A local step need only work on the cells that survive its budget test. -/
theorem update (hj : Joint D pay U) (hf : Valid D pay f) (hB : A+U ≤ B)
    (hy : ∀ i, b i ≤ y i) (j : ι) {t budget : ℝ} (ht : B-A-(∑ i, f i)+f j ≤ budget)
    (localStep : (∀ i, b i ≤ y i) → D j ≤ budget → b j ≤ t) :
    ∀ i, b i ≤ if i = j then min (y j) t else y i := by
  have dv : D j ≤ budget := by linarith only [omit_one hj hf j, hB, ht]
  intro i
  by_cases h : i = j
  · subst i
    rw [ite_eq_left rfl]
    exact le_min (hy j) (localStep hy dv)
  · simpa only [ite_eq_right h] using hy i

/-- The bound at any finite pass still dominates the actual entropies.
    The certificate producing the payment vector can change at each step. -/
theorem iterate (hj : Joint D pay U) (hB : A+U ≤ B)
    (t z : ℕ → ι → ℝ) (budget : ℕ → ℝ) (focus : ℕ → ι)
    (h₀ : ∀ i, b i ≤ t 0 i)
    (hv : ∀ k, (∀ i, b i ≤ t k i) → Valid D pay (z k))
    (hc : ∀ k, B-A-(∑ i, z k i)+z k (focus k) ≤ budget k)
    (hl : ∀ k, (∀ i, b i ≤ t k i) → D (focus k) ≤ budget k →
      b (focus k) ≤ t (k+1) (focus k))
    (ho : ∀ k i, i ≠ focus k → t k i ≤ t (k+1) i)
    (k : ℕ) : ∀ i, b i ≤ t k i := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    have h := omit_one hj (hv k ih) (focus k)
    have d : D (focus k) ≤ budget k := by linarith only [h,hB,hc k]
    intro i
    by_cases e : i = focus k
    · subst i
      exact hl k ih d
    · exact (ih i).trans (ho k i e)

omit [DecidableEq ι] in
/-- The entropy test can finish a pass whose payment sum is insufficient. -/
theorem final_test {H cap n r : ℝ} (hH : H ≤ (n-r)*cap + ∑ i, b i)
    (hy : A+U ≤ B → ∀ i, b i ≤ y i)
    (ht : (n-r)*cap + (∑ i, y i) < H) : B < A+U := by
  exact lt_of_not_ge fun h => (not_le.mpr ht) (total hH (hy h))

omit [DecidableEq ι] in
/-- An entire scan can also rule out every dimension through a cutoff. -/
theorem larger_dimension {H cap n r k : ℝ} (hc : 0 ≤ cap)
    (hh : H ≤ (n-r)*cap + ∑ i, b i) (hy : ∀ i, b i ≤ y i)
    (ht : (k-r)*cap+(∑ i, y i) < H) : k < n :=
  lower_dimension hc (total hh hy) ht

/-- The small and large prefix-mass cases can use different suffix lengths. -/
theorem branch {x Z B c M H : ℝ} (seven : Prop)
    (h₇ : seven → B < Z)
    (count : ¬seven → x < 1/5 → B < H)
    (zero : ¬seven → x < 1/5 → H ≤ Z)
    (six : 1/5 ≤ x → B-M*c < Z-M*c) : B < Z := by
  by_cases h : seven
  · exact h₇ h
  rcases lt_or_ge x (1/5) with hx|hx
  · exact (count h hx).trans_le (zero h hx)
  · linarith only [six hx]

/-- Combining the six numerical exclusion intervals. All assumptions
    refer to the same minimum counterexample, with separated columns. -/
theorem range653 {m n : ℕ} (odd : m % 2 = 1) (hn : 15 ≤ n) (hm : 2*n+1 ≤ m)
    (a : n = 15 → 31 ≤ m → m ≤ 559 → False) (b : n = 15 → 561 ≤ m → m ≤ 599 → False)
    (c : n = 15 → 601 ≤ m → m ≤ 651 → False)
    (d : 16 ≤ n → 33 ≤ m → m ≤ 617 → False) (e : 16 ≤ n → 619 ≤ m → m ≤ 639 → False)
    (f : 16 ≤ n → 641 ≤ m → m ≤ 651 → False) : 653 ≤ m := by
  by_cases t : n = 15
  · have l : 561 ≤ m := by have q := lt_of_not_ge (a t (by omega)); omega
    have p : 601 ≤ m := by have q := lt_of_not_ge (b t l); omega
    have q := lt_of_not_ge (c t p)
    omega
  · have u : 16 ≤ n := by omega
    have l : 619 ≤ m := by have q := lt_of_not_ge (d u (by omega)); omega
    have p : 641 ≤ m := by have q := lt_of_not_ge (e u l); omega
    have q := lt_of_not_ge (f u p)
    omega

lemma degree326 {d : ℕ} (h : 653 ≤ 2*d+1) : 326 ≤ d := by omega

end Frankl.FeedbackEntropy
