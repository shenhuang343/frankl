module

public import Frankl.TripleSmall

/-!
# Summing the pairwise bounds on all but one direction
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t d q y z a b : ℝ} {g r f : α → ℝ}

noncomputable def extra (h d a : ℝ) : ℝ :=
  a-3*limit/2+(h-d)/2

lemma isolate (hi : i ∈ V) (pos : ∀ j ∈ V, 0 ≤ g j)
    (p : ∀ j ∈ V, i ≠ j → a ≤ r i+r j) :
    a*((∑ j ∈ V, g j)-g i)+r i*(2*g i-∑ j ∈ V, g j) ≤ ∑ j ∈ V, r j*g j := by
  have v : (a-r i)*(∑ j ∈ V.erase i, g j) ≤ ∑ j ∈ V.erase i, r j*g j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j x
    obtain ⟨e,t⟩ := mem_erase.mp x
    exact mul_le_mul_of_nonneg_right (by linarith only [p j t e.symm]) (pos j t)
  have x := add_sum_erase V g hi
  have y := add_sum_erase V (fun j => r j*g j) hi
  rw [← x,← y]
  linarith only [v]

lemma distribute (pos : ∀ j ∈ V, 0 ≤ g j)
    (p : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → a ≤ r i+r j) :
    a*(∑ j ∈ V, g j)/2 ≤ ∑ j ∈ V, r j*g j ∨
      ∃ i ∈ V, (∑ j ∈ V, g j) < 2*g i ∧
        a*((∑ j ∈ V, g j)-g i)+r i*(2*g i-∑ j ∈ V, g j) ≤ ∑ j ∈ V, r j*g j := by
  by_cases u : ∀ i ∈ V, a/2 ≤ r i
  · left
    rw [mul_div_right_comm,mul_sum]
    exact sum_le_sum fun j x => mul_le_mul_of_nonneg_right (u j x) (pos j x)
  push Not at u
  obtain ⟨i,x,w⟩ := u
  have k := isolate x pos (p i x)
  rcases lt_or_ge (∑ j ∈ V, g j) (2*g i) with l|l
  · exact Or.inr ⟨i,x,l,k⟩
  left
  linarith only [k,mul_nonneg (sub_nonneg.mpr w.le) (sub_nonneg.mpr l)]

lemma majority_max (hi : i ∈ V) (pos : ∀ j ∈ V, 0 ≤ g j)
    (w : (∑ j ∈ V, g j) < 2*g i) : ∀ j ∈ V, g j ≤ g i := by
  intro j x
  by_cases e : j = i
  · rw [e]
  have b := single_le_sum (s:=V.erase i) (f:=g) (fun k t => pos k (mem_of_mem_erase t))
    (mem_erase.mpr ⟨e,x⟩)
  linarith only [b,add_sum_erase V g hi,w]

omit [DecidableEq α] in
lemma collect (V : Finset α) (h : ℝ) (g f : α → ℝ) :
    (∑ j ∈ V, (offset+f j)*g j) =
      (offset+3*limit/2-h/2)*(∑ j ∈ V, g j)+(∑ j ∈ V, (g j)^2)/2 +
        ∑ j ∈ V, extra h (g j) (f j)*g j := by
  rw [mul_sum,sum_div,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold extra
  ring


end Frankl.TripleFC
