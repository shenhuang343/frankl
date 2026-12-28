module

public import Frankl.LocalWeights

/-!
# The last six columns in the minimum-shadow order

The row-by-row search is outside Lean. This file proves the top-row
test for each suffix, the change of scale, the deficit lower bound and
the arithmetic consequences of the finite certificates.
-/
@[expose] public section
namespace Frankl.SixTail
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {P : Finset (Finset α)} {V : Finset α} {i : α}

def upper (P : Finset (Finset α)) (V : Finset α) (i : α) :=
  V.powerset.filter fun Y => ∃ x ∈ P, i ∈ x ∧ x ⊆ Y

lemma active : (upper P V i).Nonempty ↔ ∃ x ∈ P, i ∈ x ∧ x ⊆ V := by
  constructor
  · rintro ⟨Y,hY⟩
    obtain ⟨h, x, hx, hix, sub⟩ := mem_filter.mp hY
    exact ⟨x,hx,hix,sub.trans (mem_powerset.mp h)⟩
  · rintro ⟨x,hx,hi,hv⟩
    exact ⟨x,mem_filter.mpr ⟨mem_powerset.mpr hv,x,hx,hi,Subset.rfl⟩⟩

lemma full_union (h : Joined P) (h₀ : ∅ ∈ P)
    (cover : ∀ i ∈ V, (upper P V i).Nonempty) : V ∈ P := by
  let A := P.filter fun x => x ⊆ V
  have ne : A.Nonempty := ⟨∅,mem_filter.mpr ⟨h₀,empty_subset _⟩⟩
  obtain ⟨x,hx,large⟩ := exists_max_image A card ne
  obtain ⟨hp,sub⟩ := mem_filter.mp hx
  have sub' : V ⊆ x := by
    intro i hi
    obtain ⟨y,hy,iy,yv⟩ := active.mp (cover i hi)
    have ha : x ∪ y ∈ A := mem_filter.mpr ⟨h _ hp _ hy,union_subset sub yv⟩
    have eq := eq_of_subset_of_card_le (subset_union_left (s₁:=x) (s₂:=y)) (large _ ha)
    rw [eq]
    exact mem_union_right _ iy
  rwa [← Subset.antisymm sub sub']

theorem top_if_nonempty (h : Joined P) (h₀ : ∅ ∈ P)
    (least : ∀ j ∈ V, #(upper P V i) ≤ #(upper P V j))
    (nonempty : ∃ x ∈ P, i ∈ x ∧ x ⊆ V) : V ∈ P :=
  full_union h h₀ fun j hj =>
    card_pos.mp ((card_pos.mpr (active.mpr nonempty)).trans_le (least j hj))

omit [DecidableEq α]

def value (n : ℤ) (X : Finset α) : ℤ := 8*n-5-16*#X

lemma tail_scale (P : Finset (Finset α)) (n : ℤ) :
    (∑ X ∈ P, value n X) = (∑ X ∈ P, value 14 X) + 8*(n-14)*#P := by
  have eq (X : Finset α) : value n X = value 14 X + 8*(n-14) := by
    unfold value
    ring
  simp only [eq, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

theorem tail_bound (n : ℤ) (hn : 14 ≤ n) (h : #P ≤ 15)
    (a : (∑ X ∈ P, value 14 X) ≤ 602)
    (b : #P = 15 → (∑ X ∈ P, value 14 X) ≤ 597) :
    (∑ X ∈ P, value n X) ≤ max (602 + 112*(n-14)) (597 + 120*(n-14)) := by
  rw [tail_scale]
  rcases h.eq_or_lt with e | l
  · refine le_max_of_le_right ?_
    have y := b e
    rw [e]
    push_cast
    linarith
  · refine le_max_of_le_left ?_
    have z : (#P:ℤ) ≤ 14 := by omega
    have q := mul_le_mul_of_nonneg_left z (by omega : 0 ≤ 8*(n-14))
    linarith

/-- Twice the sum in eighths avoids the two half-integral coefficients. -/
theorem lower_bias (R : Finset α) (d : α → ℤ) (n m δ a b : ℤ)
    (count : (#R : ℤ) = n-3) (ha : δ ≤ a) (hb : δ ≤ b)
    (hd : ∀ i ∈ R, δ ≤ d i) :
    2 * (8*m + (8*n-13)*δ) ≤ 16*m + 11*(a+b) + 16*(∑ i ∈ R, d i) := by
  have h := sum_le_sum hd
  rw [sum_const, nsmul_eq_mul,count] at h
  linarith

theorem parities (m n cap o e : ℤ)
    (odd : 8*m + (8*n-13) ≤ cap) (even : m % 2 = 0 → 8*m+2*(8*n-13) ≤ cap)
    (po : o % 2 = 1) (pe : e % 2 = 0)
    (so : cap < 8*(o+2) + (8*n-13)) (se : cap < 8*(e+2) + 2*(8*n-13)) :
    (m % 2 = 1 → m ≤ o) ∧ (m % 2 = 0 → m ≤ e) := by omega

theorem fourteen_range (m front last : ℤ) (h : m % 2 = 1)
    (col : m ≤ 4096 → 1+12*14 < m)
    (a : front ≤ 4316) (b : last ≤ 602) (deficit : 8*m+99 ≤ front+last) :
    (171 ≤ m ∧ m ≤ 539) ∨ (541 ≤ m ∧ m ≤ 579) ∨ (581 ≤ m ∧ m ≤ 601) := by
  omega

end Frankl.SixTail
