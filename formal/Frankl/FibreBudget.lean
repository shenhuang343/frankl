module

public import Frankl.RankBoundary

/-!
# Combining charges, sizes and pattern counts

The source of the per-family boundary test, the section prices and
the order enumeration are external. Here all inequalities use integers.
-/
@[expose] public section
namespace Frankl.FibreBudget
open Finset LocalWeights StoppedFibre RankBoundary

variable {α : Type*} [DecidableEq α] {P H : Finset (Finset α)}
    {V : Finset α} {w g c : ℤ}

theorem cone {q a b d t k n : ℤ} (pos : 0 ≤ q) (u : 0 ≤ a)
    (rank : a*(n-3) ≤ b*(k+t)) (score : d ≤ q*n-8*k) :
    a*(d-3*q)-q*b*t ≤ (q*b-8*a)*k := by
  linarith [mul_le_mul_of_nonneg_left rank pos,mul_le_mul_of_nonneg_left score u]

theorem strengthen {a b t k n : ℤ} (u : 0 ≤ a) (rank : a*(n-3) ≤ b*(k+t))
    (lower : g ≤ n) : a*(g-3)-b*t ≤ b*k := by
  linarith [mul_le_mul_of_nonneg_left lower u]

theorem cost_ge {a b x y : ℤ} (p : 0 < b) (h : a ≤ b*x)
    (test : b*(y-1) < a) : y ≤ x := by
  by_contra! neg
  have z := mul_le_mul_of_nonneg_left (show x ≤ y-1 by omega) p.le
  omega

theorem good (hp : ∅ ∈ P) (st : Stable P H) (e : ∅ ∈ H) (a : 0 ≤ w) (b : w = (#V : ℤ)-2)
    (mass : g ≤ #P) (cost : c ≤ ∑ X ∈ P, bill V X) :
    w*g+c ≤ w*#H+∑ X ∈ H, bill V X := by
  have sub : P ⊆ H := by
    intro X hx
    simpa using st.2 _ e X hx
  · have x := sum_le_sum_of_subset_of_nonneg (f := fun X => w+bill V X) sub (by
      intro X _ h
      have p := card_pos.mpr (ne_empty_iff_nonempty.mp (show X ≠ ∅ by rintro rfl; exact h hp))
      unfold bill
      omega)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at x
    linarith [mul_le_mul_of_nonneg_left mass a]

lemma bad (test : BoundaryTest P V) (hv : H ⊆ V.powerset) (st : Stable P H)
    (ne : H.Nonempty) (top : V ∈ P) (v : 2 ≤ #V) (no : ∅ ∉ H) :
    2 ≤ ∑ X ∈ H, bill V X := by
  obtain ⟨X,hx⟩ := ne
  have eq := union_eq_right.mpr (mem_powerset.mp (hv hx))
  have p := st.2 X hx V top
  rw [eq] at p
  exact (missing_empty v p no).trans (test H hv st)

omit [DecidableEq α] in
theorem charge_count {T : Finset α} {z : α} {A : α → ℤ} {poor : α → Prop}
    [DecidablePred poor] {C : ℤ} [DecidableEq α]
    (hz : z ∈ T) (np : ¬poor z) (first : c ≤ A z) (pos : ∀ x ∈ T, 0 ≤ A x)
    (extra : ∀ x ∈ T, poor x → 2 ≤ A x) (budget : (∑ x ∈ T, A x) ≤ C) :
    2*(#{x ∈ T | poor x} : ℤ) ≤ C-c := by
  have eq : {x ∈ T.erase z | poor x} = {x ∈ T | poor x} := by
    ext x
    simp only [mem_filter,mem_erase]
    grind
  have h : (∑ x ∈ T.erase z, if poor x then (2:ℤ) else 0) ≤ ∑ x ∈ T.erase z, A x := by
    refine sum_le_sum fun x hx => ?_
    split
    · exact extra x (mem_erase.mp hx).2 ‹_›
    exact pos x (mem_erase.mp hx).2
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul] at h
  rw [← sum_erase_add T A hz] at budget
  omega

omit [DecidableEq α] in
theorem total {T : Finset α} {A N : α → ℤ} {poor : α → Prop} [DecidablePred poor]
    {h s C m e b : ℤ}
    (budget : (∑ x ∈ T, A x) ≤ C) (size : (∑ x ∈ T, N x) = m-e)
    (cost : ∀ x ∈ T, if poor x then s ≤ w*N x + A x else h ≤ w*N x + A x)
    (hs : s ≤ h) (badCount : (#{x ∈ T | poor x} : ℤ) ≤ b) :
    h*#T ≤ w*(m-e)+C+(h-s)*b := by
  have z : (∑ x ∈ T, (h - (if poor x then h-s else 0))) ≤
      ∑ x ∈ T, (w*N x + A x) := by
    refine sum_le_sum fun x hx => ?_
    have u := cost x hx
    split_ifs at * <;> omega
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    sum_add_distrib,← mul_sum,size] at z
  linarith [mul_le_mul_of_nonneg_left badCount (sub_nonneg.mpr hs)]

theorem impossible {t m e h b s C L : ℤ} (size : 685 ≤ m)
    (positive : 0 < h) (patterns : 0 ≤ L) (rows : m+1 ≤ 2*L*t)
    (budget : h*t ≤ w*(m-e)+C+(h-s)*b)
    (slope : 2*L*w ≤ h) (initial : L*(w*(685-e)+C+(h-s)*b) < 343*h) :
    False := by
  linarith [mul_le_mul_of_nonneg_left rows positive.le,
    mul_le_mul_of_nonneg_left budget patterns,
    mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr size)]

end Frankl.FibreBudget
