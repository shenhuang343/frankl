module

public import Frankl.DoubleBudget

/-!
# A single projection starting at 653 rows

Only the ceiling of half the guaranteed internal size is needed.
A group with no singleton and no empty trace may spend two units.
The boundary lemma and the integer enumeration are separate inputs.
-/
@[expose] public section
namespace Frankl.EarlyProjection
open Finset LocalWeights StoppedFibre RankBoundary

variable {w g c h v C L m e b : ℤ}

theorem prices (price : 2 ≤ w) (size : 2 ≤ g) (bill : 0 ≤ c)
    (full : h = w*g+c) (alt : v = w*((g+1)/2)+2) :
    v ≤ h ∧ 2*v-h ≤ w+4 := by
  have a := mul_le_mul_of_nonneg_left (show (g+1)/2 + 1 ≤ g by omega)
    (show 0 ≤ w by omega)
  have d := mul_le_mul_of_nonneg_left (show 2*((g+1)/2) ≤ g+1 by omega)
    (show 0 ≤ w by omega)
  constructor <;> linarith

def units (w g h n j : ℤ) : ℤ :=
  if h ≤ w*n+j then 0 else if g ≤ 2*n then 1 else 2

theorem usual {n j : ℤ} (full : h ≤ w*n+j) :
    units w g h n j = 0 := by simp [units,full]

theorem group {n j : ℤ} (price : 2 ≤ w) (alt : v = w*((g+1)/2)+2)
    (gap : 2*v-h ≤ w+4) (size : 1 ≤ n) (bill : 0 ≤ j)
    (rule : h ≤ w*n+j ∨ 2 ≤ j ∧ (g ≤ 2*n ∨ 4 ≤ j)) :
    2*units w g h n j ≤ j ∧ h-(h-v)*units w g h n j ≤ w*n+j := by
  unfold units
  split
  · simp only [mul_zero, sub_zero]
    exact ⟨bill,by assumption⟩
  next x =>
    obtain ⟨cost,k⟩ := rule.resolve_left x
    split
    next y =>
      have p := mul_le_mul_of_nonneg_left (show (g+1)/2 ≤ n by omega)
        (show 0 ≤ w by omega)
      constructor <;> linarith
    next y =>
      have p := mul_le_mul_of_nonneg_left size (show 0 ≤ w by omega)
      have := k.resolve_left y
      constructor <;> linarith

theorem stop_group {α : Type*} [DecidableEq α] {P R : Finset (Finset α)}
    {V : Finset α} (test : BoundaryTest P V) (rv : R ⊆ V.powerset)
    (empty : ∅ ∈ P) (st : Stable P R) (rank : 4 ≤ #V) (top : V ∈ R)
    (size : g ≤ #P) (cost : c ≤ ∑ X ∈ P, bill V X)
    (price : w = (#V : ℤ) - 2) (full : h = w*g+c) :
    h ≤ w*#R + ∑ X ∈ R, bill V X ∨
      2 ≤ ∑ X ∈ R, bill V X ∧ (g ≤ 2*#R ∨ 4 ≤ ∑ X ∈ R, bill V X) := by
  by_cases e : ∅ ∈ R
  · exact Or.inl (full ▸ FibreBudget.good empty st e (by omega) price size cost)
  obtain ⟨a,b⟩ := DoubleBudget.unit_choice test rv st rank top e
  exact Or.inr ⟨a,by omega⟩

theorem budget {ι : Type*} [DecidableEq ι] {T : Finset ι} {z : ι}
    {n j : ι → ℤ} (hz : z ∈ T) (price : 2 ≤ w) (size : 2 ≤ g) (bill : 0 ≤ c)
    (full : h = w*g+c) (alt : v = w*((g+1)/2)+2)
    (height : ∀ i ∈ T, 1 ≤ n i) (debt : ∀ i ∈ T, 0 ≤ j i)
    (rows : (∑ i ∈ T, n i) = m-e) (mass : (∑ i ∈ T, j i) ≤ C)
    (first : c ≤ j z) (initial : h ≤ w*n z+j z)
    (rule : ∀ i ∈ T, h ≤ w*n i+j i ∨ 2 ≤ j i ∧ (g ≤ 2*n i ∨ 4 ≤ j i)) :
    h*(#T : ℤ) ≤ w*(m-e)+C+(h-v)*((C-c)/2) := by
  have ⟨tiny,gap⟩ := prices price size bill full alt
  let d := fun i => units w g h (n i) (j i)
  have part (i) (a : i ∈ T) := group price alt gap (height i a) (debt i a) (rule i a)
  have cnt : (∑ i ∈ T, d i) ≤ (C-c)/2 :=
    DoubleBudget.charge_count hz mass (fun i a => (part i a).1) first
      (usual initial) (by omega)
  exact DoubleBudget.ledger cnt tiny mass rows (fun i a => (part i a).2)

theorem impossible {t : ℤ} (size : 653 ≤ m) (pos : 0 < h) (pat : 0 ≤ L)
    (rows : m+1 ≤ 2*L*t) (cost : h*t ≤ w*(m-e)+C+(h-v)*b)
    (slope : 2*L*w ≤ h) (start : L*(w*(653-e)+C+(h-v)*b) < 327*h) :
    False := by
  linarith [mul_le_mul_of_nonneg_left rows pos.le,
    mul_le_mul_of_nonneg_left cost pat,
    mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr size)]

theorem short_tail {s n p score : ℤ} (short : (s = 2 ∧ n ≤ 2 ∧ p = 5042) ∨
    (s = 3 ∧ n ≤ 4 ∧ p = 4983)) (bill : 0 ≤ c)
    (low : 5358 ≤ score) (up : score ≤ p+(107-8*s)*n-8*c) : False := by
  rcases short with ⟨rfl,a,rfl⟩|⟨rfl,a,rfl⟩ <;> omega

theorem row_bound {n : ℤ} (odd : ∃ D, m = 2*D+1) (size : 653 ≤ m)
    (dim : 15 ≤ n) (edges : 5 ≤ e) (orders : n = 15 → 5 ≤ e → e ≤ 9 → False)
    (fixed : n = 15 → 10 ≤ e → m ≤ 699 → False)
    (first : 16 ≤ n → m ≤ 683 → False)
    (last : 16 ≤ n → 685 ≤ m → m ≤ 699 → False) : 701 ≤ m := by
  obtain ⟨D,a⟩ := odd
  by_contra! small
  by_cases k : n = 15
  · have more : 10 ≤ e := by by_contra! b; exact orders k edges (by omega)
    exact fixed k more (by omega)
  have lower : 16 ≤ n := by omega
  have big : 685 ≤ m := by
    by_contra! neg
    exact first lower (by omega)
  exact last lower big (by omega)

end Frankl.EarlyProjection
