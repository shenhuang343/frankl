module

public import Frankl.ThirtyOneRestrict

/-!
# Preserving subset bounds with an allowance of one third
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}

omit [DecidableEq α] in
lemma extend_step (p : 0 ≤ r) (k : ℕ) (z : k ≤ 3) {a b : ℝ}
    (i : ((2:ℝ)^k-1)*a ≤ k*r) (w : k = 0 → a = 0) (v : b ≤ -r/3) :
    ((2:ℝ)^(k+1)-1)*(a+b) ≤ (↑k+1)*r := by
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with h|h|h|h
  · rw [w h,h]
    norm_num
    linarith only [p,v]
  all_goals norm_num [h] at i ⊢; linarith only [p,v,i]

theorem relax_series (q : Series V f n r) (p : 0 ≤ r) (a : n ≤ 4)
    (v : ∀ i ∈ V, g i ≤ f i ∨ g i ≤ -r/3) : Series V g n r := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro w l u
    by_cases y : ∀ i ∈ S, g i ≤ f i
    · exact (mul_le_mul_of_nonneg_left (sum_le_sum y)
        (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))).trans (q S w l u)
    push Not at y
    obtain ⟨i,hi,lt⟩ := y
    have b := (v i (w hi)).resolve_left lt.not_ge
    have e := card_erase_add_one hi
    have o : #(S.erase i) = 0 → ∑ j ∈ S.erase i, g j = 0 := by
      intro h
      simp [card_eq_zero.mp h]
    have c : ((2:ℝ)^#(S.erase i)-1)*(∑ j ∈ S.erase i, g j) ≤ #(S.erase i)*r := by
      by_cases z : #(S.erase i) = 0
      · simp [z]
      exact ih (S.erase i) (erase_ssubset hi) ((erase_subset ..).trans w) (by omega) (by omega)
    have d := extend_step p _ (by omega) c o b
    rw [sum_erase_add _ _ hi,← Nat.cast_add_one,e] at d
    exact d

theorem original_series (q : Series V f 4 r) (p : 0 ≤ r) (a : z+r=1/4)
    (h : ∀ i ∈ V, g i ≤ z)
    (v : ∀ i ∈ V, g i ≤ f i ∨ g i ≤ -(5/64)) : Series V g 4 r := by
  rcases le_total r (15/64) with l|l
  · apply relax_series q p le_rfl
    intro i t
    exact (v i t).imp_right (by intro b; linarith only [l,b])
  intro S w lo hi
  have b : ∑ i ∈ S, g i ≤ #S*z := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=S) (fun i x => h _ (w x))
  rcases show #S = 1 ∨ #S = 2 ∨ #S = 3 ∨ #S = 4 by omega with y|y|y|y <;>
    norm_num [y] at b ⊢ <;> linarith only [a,l,b]


end Frankl.NearQuarter
