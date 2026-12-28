module

public import Frankl.ForkBases

/-!
# Signed projections in fourteen columns

An unpaired six-edge projection can have degrees above half. The lower
profile of the degree gaps works for *every* choice of the first three
columns. Even at a stop, only seven columns can remain.
-/
@[expose] public section
namespace Frankl.StopScore
open Finset WeakBias

variable {α : Type*} [DecidableEq α] {V L N A S : Finset α} {d : α → ℤ}

def profile (A N L : Finset α) (x : α) : ℤ :=
  -1 + (if x ∈ A then 4 else 0) + (if x ∈ N then 2 else 0) +
    (if x ∈ L then 2 else 0)

lemma from_counts (x : α) (a : α → ℕ)
    (bound : 2 + (if x ∈ A then 2 else 0) + (if x ∈ N then 1 else 0) +
      (if x ∈ L then 1 else 0) ≤ a x) :
    profile A N L x ≤ 2*(a x : ℤ)-5 := by
  unfold profile
  split_ifs at * <;> omega

lemma profile_max (A N L : Finset α) (x : α) : profile A N L x ≤ 7 := by
  unfold profile
  split_ifs <;> decide

lemma profile_sum (S A N L : Finset α) :
    (∑ x ∈ S, profile A N L x) = -(#S : ℤ) + 4*↑(#(S ∩ A)) + 2*↑(#(S ∩ N)) +
      2*↑(#(S ∩ L)) := by
  have h (Z : Finset α) (c : ℤ) :
      (∑ x ∈ S, if x ∈ Z then c else 0) = ↑(#(S ∩ Z))*c := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  simp only [profile,sum_add_distrib,h,sum_const,nsmul_eq_mul]
  ring

/-- The correction has a common denominator of two. -/
def doubled (m : ℕ) (d : α → ℤ) (V : Finset α) (i j k : α) : ℤ :=
  16*m + 16*(∑ x ∈ V, d x) - 16*d i - 5*(d j+d k)

lemma increasing (m : ℕ) {f : α → ℤ} (le : ∀ x ∈ V, f x ≤ d x)
    {i j k : α} (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    doubled m f V i j k ≤ doubled m d V i j k := by
  have a := mem_erase.mpr ⟨ij.symm,hj⟩
  have b := mem_erase.mpr ⟨jk.symm,mem_erase.mpr ⟨ik.symm,hk⟩⟩
  have h : (∑ x ∈ ((V.erase i).erase j).erase k, f x) ≤
      ∑ x ∈ ((V.erase i).erase j).erase k, d x := by
    refine sum_le_sum fun x hx => le x ?_
    exact (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2
  have e := le j hj
  have g := le k hk
  unfold doubled
  rw [← add_sum_erase _ f hi,← add_sum_erase _ f a,← add_sum_erase _ f b,
    ← add_sum_erase _ d hi,← add_sum_erase _ d a,← add_sum_erase _ d b]
  omega

theorem six_lower {m : ℕ} (mass : 647 ≤ m) (size : #V = 14)
    (av : A ⊆ V) (nv : N ⊆ V) (lv : L ⊆ V)
    (a : 8 ≤ #A) (n : 7 ≤ #N) (l : 6 ≤ #L)
    (cost : ∀ x ∈ V, profile A N L x ≤ d x)
    {i j k : α} (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    2*5437 ≤ doubled m d V i j k := by
  refine le_trans ?_ (increasing m cost hi hj hk ij ik jk)
  rw [doubled,profile_sum,inter_eq_right.mpr av,inter_eq_right.mpr nv,inter_eq_right.mpr lv]
  have := profile_max A N L i
  have := profile_max A N L j
  have := profile_max A N L k
  omega

theorem seven_left (size : #V = 14) (sv : S ⊆ V) (av : A ⊆ V) (nv : N ⊆ V)
    (a : 8 ≤ #A) (n : 7 ≤ #N)
    (cost : ∀ x ∈ V, profile A N L x ≤ d x) (stop : (∑ x ∈ S, d x) ≤ 0) :
    #S ≤ 7 ∧ -(∑ x ∈ S, d x) ≤ #S ∧ (#S = 7 → -(∑ x ∈ S, d x) ≤ 3) := by
  have b : (∑ x ∈ S, profile A N L x) ≤ ∑ x ∈ S, d x :=
    sum_le_sum fun _ hx => cost _ (sv hx)
  rw [profile_sum] at b
  have ha := card_le_card (union_subset sv av)
  have hn := card_le_card (union_subset sv nv)
  have e := card_union_add_card_inter S A
  have f := card_union_add_card_inter S N
  omega

omit [DecidableEq α] in
/-- Per-fibre nonnegativity of the surplus is supplied by the stopping
estimate applied within each fibre. -/
theorem one_fibre {β : Type*} [DecidableEq β] {P : Finset β}
    {b : β → ℤ} {z : β} (hz : z ∈ P) (ok : ∀ w ∈ P, 0 ≤ b w)
    (eq : (∑ w ∈ P, b w) = -(∑ x ∈ S, d x)) :
    0 ≤ b z ∧ b z ≤ -(∑ x ∈ S, d x) ∧ (∑ x ∈ S, d x) ≤ 0 := by
  have h := single_le_sum ok hz
  have := ok z hz
  omega

end Frankl.StopScore
