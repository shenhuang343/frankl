module

public import Frankl.Information
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card

/-!
# A lower bound from the all-zero output on selected coordinates

Keep the masses of all nonempty rows in the divergence calculation.
A selected subfamily of these rows has an upper bound on its total
input and output mass. Each selected row also supplies an individual
lower bound on a linear combination of the reference mass, slack
and input mass.
-/

@[expose] public section
noncomputable section
namespace Frankl.ZeroEvent
open Finset Real Information

def loss (x y : ℝ) := term x y - x + y

lemma loss_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ loss x y := by
  unfold loss
  linarith only [term_ge_sub hx hy.le (fun _ => hy)]

lemma scale {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hm : 0 < m) :
    loss (m*x) (m*y) = m*loss x y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,loss,term]
  unfold loss term
  rw [log_mul hm.ne' h.ne',log_mul hm.ne' hy.ne']
  ring

lemma price {x y g v : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hg : 0 ≤ g) :
    (1-exp (-v))*(y+g)-v*x ≤ loss x y+g := by
  have h := tangent (a:=exp (-v)) (b:=1) hx hy.le (exp_pos _) one_pos (fun _ => hy)
  rw [log_exp, log_one, div_one] at h
  unfold loss
  linarith only [h,mul_nonneg (exp_pos (-v)).le hg]

lemma unit_price {x y g v t f b : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hg : 0 ≤ g) (hv : 0 ≤ v) (h : b ≤ y+g+t*f) :
    (1-exp (-v))*(b-t*f)-v*x ≤ loss x y+g := by
  have he := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hv))
  have w := mul_le_mul_of_nonneg_left (show b-t*f ≤ y+g by linarith only [h]) he
  linarith only [w, price (v:=v) hx hy hg]

variable {ι : Type*} {A R : Finset ι} {p y g f : ι → ℝ}

lemma selected {v t b : ℝ} (hv : 0 ≤ v)
    (hp : ∀ i ∈ A, 0 ≤ p i) (hy : ∀ i ∈ A, 0 < y i) (hg : ∀ i ∈ A, 0 ≤ g i)
    (hb : ∀ i ∈ A, b ≤ y i+g i+t*f i) :
    (1-exp (-v))*(A.card*b-t*(∑ i ∈ A, f i))-v*(∑ i ∈ A, p i)
        ≤ ∑ i ∈ A, (loss (p i) (y i)+g i) := by
  have h := sum_le_sum (s:=A) fun i hi =>
    unit_price (hp i hi) (hy i hi) (hg i hi) hv (hb i hi)
  simpa only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using h

theorem bound {v t b P F : ℝ} {n : ℕ}
    (hs : A ⊆ R) (hc : n ≤ A.card) (hv : 0 ≤ v) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hp : ∀ i ∈ R, 0 ≤ p i) (hy : ∀ i ∈ R, 0 < y i) (hg : ∀ i ∈ R, 0 ≤ g i)
    (hl : ∀ i ∈ A, b ≤ y i+g i+t*f i)
    (hP : (∑ i ∈ A, p i) ≤ P) (hF : (∑ i ∈ A, f i) ≤ F) :
    (1-exp (-v))*(n*b-t*F)-v*P ≤ ∑ i ∈ R, (loss (p i) (y i)+g i) := by
  have he := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hv))
  have hc' : (n:ℝ) ≤ A.card := Nat.cast_le.mpr hc
  have hin := sub_le_sub (mul_le_mul_of_nonneg_right hc' hb) (mul_le_mul_of_nonneg_left hF ht)
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hin he) (mul_le_mul_of_nonneg_left hP hv)).trans ?_
  refine (selected hv (p:=p) (fun i hi => hp i (hs hi))
    (fun i hi => hy i (hs hi)) (fun i hi => hg i (hs hi)) hl).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hs fun i hi _ =>
    add_nonneg (loss_nonneg (hp i hi) (hy i hi)) (hg i hi)


variable {α : Type*} [DecidableEq α] {𝓕 : Finset (Finset α)}
  {ν : Finset α → ℝ} {I : Finset α}

def avoid (𝓕 : Finset (Finset α)) (I : Finset α) :=
  𝓕.filter (fun X => Disjoint X I)

def output (𝓕 : Finset (Finset α)) (ν : Finset α → ℝ) (X : Finset α) :=
  ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, if A ∪ B = X then ν A * ν B else 0

lemma mem_avoid {X : Finset α} :
    X ∈ avoid 𝓕 I ↔ X ∈ 𝓕 ∧ Disjoint X I := mem_filter

lemma output_nonneg (hν : ∀ X ∈ 𝓕, 0 ≤ ν X) (X : Finset α) :
    0 ≤ output 𝓕 ν X := by
  refine sum_nonneg fun A ha => sum_nonneg fun B hb => ?_
  split
  · exact mul_nonneg (hν A ha) (hν B hb)
  · exact le_rfl

lemma sum_output {T : Finset (Finset α)} :
    ∑ X ∈ T, output 𝓕 ν X =
    ∑ A ∈ 𝓕, ∑ B ∈ 𝓕, if A ∪ B ∈ T then ν A * ν B else 0 := by
  unfold output
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  exact sum_ite_eq _ _ (fun _ => ν A * ν B)

/-- This identity uses closure only to ensure the join lands in the family. -/
theorem squared (hc : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, X ∪ Y ∈ 𝓕) :
    ∑ X ∈ avoid 𝓕 I, output 𝓕 ν X = (∑ X ∈ avoid 𝓕 I, ν X)^2 := by
  rw [sum_output,pow_two]
  conv_rhs => unfold avoid; rw [sum_filter,sum_mul]
  refine sum_congr rfl fun A ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B hb => ?_
  simp only [mem_avoid,hc A ha B hb,true_and,disjoint_union_left]
  split_ifs <;> simp_all

lemma output_bound {T : Finset (Finset α)} {x M m : ℝ}
    (hc : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, X ∪ Y ∈ 𝓕) (hν : ∀ X ∈ 𝓕, 0 ≤ ν X)
    (hs : T ⊆ avoid 𝓕 I) (hm : 0 ≤ m) (hM : m ≤ M)
    (hx : ∑ X ∈ avoid 𝓕 I, ν X ≤ x) :
    ∑ X ∈ T, m*output 𝓕 ν X ≤ M*x^2 := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=output 𝓕 ν) hs
    (fun X _ _ => output_nonneg hν X)
  rw [squared hc] at h
  have hn : 0 ≤ ∑ X ∈ avoid 𝓕 I, ν X :=
    sum_nonneg fun X hX => hν X (mem_avoid.mp hX).1
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h.trans (pow_le_pow_left₀ hn hx 2)) hm).trans
    (mul_le_mul_of_nonneg_right hM (sq_nonneg x))

lemma input_bound {T : Finset (Finset α)} {x s L : ℝ}
    (he : ∅ ∈ 𝓕) (hν : ∀ X ∈ 𝓕, 0 ≤ ν X)
    (hs : T ⊆ (avoid 𝓕 I).erase ∅) (h : 0 ≤ s) (hz : s*ν ∅ = L)
    (hx : ∑ X ∈ avoid 𝓕 I, ν X ≤ x) :
    ∑ X ∈ T, s*ν X ≤ s*x-L := by
  have z : (∅ : Finset α) ∈ avoid 𝓕 I := mem_avoid.mpr ⟨he,by simp⟩
  have ht := sum_le_sum_of_subset_of_nonneg (f:=ν) hs
    (fun X hX _ => hν X (mem_avoid.mp (mem_of_mem_erase hX)).1)
  have hu : (∑ X ∈ T, ν X) + ν ∅ ≤ x := by
    exact (add_le_add_left ht _).trans ((sum_erase_add _ ν z).le.trans hx)
  rw [← mul_sum]
  have hb := mul_le_mul_of_nonneg_left hu h
  rw [mul_add,hz] at hb
  exact le_sub_iff_add_le.mpr hb


/-- A family-level zero-output inequality. The hypothesis on T separates
the combinatorial counting statement from the divergence argument. -/
theorem certificate {T : Finset (Finset α)} {x m M s v t b L : ℝ} {n : ℕ}
    {V G : Finset α → ℝ}
    (hc : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, X ∪ Y ∈ 𝓕)
    (he : ∅ ∈ 𝓕) (hν : ∀ X ∈ 𝓕, 0 ≤ ν X)
    (hts : T ⊆ (avoid 𝓕 I).erase ∅) (hn : n ≤ T.card)
    (hm : 0 < m) (hM : m ≤ M) (hs : 0 ≤ s) (hz : s*ν ∅ = L)
    (hx : ∑ X ∈ avoid 𝓕 I, ν X ≤ x)
    (hv : 0 ≤ v) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hV : ∀ X ∈ 𝓕.erase ∅, 0 < V X) (hG : ∀ X ∈ 𝓕.erase ∅, 0 ≤ G X)
    (hl : ∀ X ∈ T, b ≤ V X+G X+t*(s*ν X)) :
    (1-exp (-v))*(n*b-t*(s*x-L))-v*(M*x^2) ≤
      m*(∑ X ∈ 𝓕.erase ∅, (loss (output 𝓕 ν X) (V X/m)+G X/m)) := by
  have ht' : T ⊆ avoid 𝓕 I := fun X hX => mem_of_mem_erase (hts hX)
  have ht'' : T ⊆ 𝓕.erase ∅ := fun X hX =>
    mem_erase.mpr ⟨(mem_erase.mp (hts hX)).1,(mem_avoid.mp (ht' hX)).1⟩
  have ho := output_bound hc hν ht' hm.le hM hx
  have hi := input_bound he hν hts hs hz hx
  refine (bound ht'' hn hv ht hb (fun X _ => mul_nonneg hm.le (output_nonneg hν X))
    hV hG hl ho hi).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun X hX => ?_
  have e := scale (output_nonneg hν X) (div_pos (hV X hX) hm) hm
  rw [mul_div_cancel₀ _ hm.ne'] at e
  rw [e, mul_add, mul_div_cancel₀ _ hm.ne']

lemma scaled_certificate {m M D B : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (h : B ≤ m*D) (hB : 0 ≤ B) : B ≤ M*D := by
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_right (hB.trans h) hm
  exact h.trans (mul_le_mul_of_nonneg_right hM hd)

end Frankl.ZeroEvent
