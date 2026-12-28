module

public import Frankl.UpperProfile

/-!
# Bounds for a split against the two affine lines
-/

@[expose] public section
namespace Frankl.BinaryGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {N a b q u w : ℝ}

lemma first_slope (p : 0 < q) (small : q ≤ N) (l : a ≤ q) (h : 3*b ≤ q) :
    N*b/q ≤ b+(N-a)/3 := by
  apply (div_le_iff₀ p).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right l p.le]

lemma first_residue (p : 0 < q) (x : 0 ≤ N) (l : 0 ≤ b)
    (h : 3*b ≤ q) (s : 4*N ≤ q)
    (r : u ≤ 0 ∨ u ≤ 3*b/2-2*N) :
    8*N*b/q + u ≤ 2*b := by
  have y : 8*N*b/q ≤ 2*b := by
    apply (div_le_iff₀ p).mpr
    linarith only [mul_le_mul_of_nonneg_right s l]
  have z : 8*N*b/q ≤ 8*N/3 := by
    apply (div_le_iff₀ p).mpr
    linarith only [mul_le_mul_of_nonneg_left h x]
  rcases r with r|r
  · linarith only [y,r]
  rcases le_total (3*b) (4*N) with v|v <;> linarith only [r,y,z,v]

noncomputable def slack (a b q N : ℝ) :=
  11*b/6 - 8*N*b/q + max 0 ((11*N/2-a)/6)

lemma slack_positive (p : 0 < q) (l : a ≤ q) (g : N ≤ b)
    (x : 0 ≤ N) (h : 3*b ≤ q) (s : 4*N ≤ q) :
    0 ≤ slack a b q N := by
  unfold slack
  have i := le_max_left (0:ℝ) ((11*N/2-a)/6)
  have j := le_max_right (0:ℝ) ((11*N/2-a)/6)
  by_cases t : 6*N ≤ q
  · have e : 8*N*b/q ≤ 4*b/3 := by
      apply (div_le_iff₀ p).mpr
      linarith only [mul_le_mul_of_nonneg_right t (x.trans g)]
    linarith only [i,e,x,g]
  have k : 8*N*b/q ≤ 2*b-(q-4*N)/6 := by
    apply (div_le_iff₀ p).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr s)
      (show 0 ≤ 12*b-q by linarith only [x,g,t])]
  by_cases c : 2*b ≤ 3*N
  · linarith only [k,c,l,j]
  have d : 8*N*b/q ≤ 8*N/3 := by
    apply (div_le_iff₀ p).mpr
    linarith only [mul_le_mul_of_nonneg_left h x]
  linarith only [x,j,l,t,d,c,h,i]



lemma second_residue (p : 0 < q) (l : a ≤ q) (g : N ≤ b)
    (x : 0 ≤ N) (h : 3*b ≤ q) (s : 4*N ≤ q)
    (r : u ≤ 0 ∨ u ≤ 4*b/3 - 7*N/4 ∨ u ≤ 11*b/6 - 8*N/3) :
    u ≤ slack a b q N := by
  rcases r with r|r|r
  · exact r.trans (slack_positive p l g x h s)
  · unfold slack
    rcases le_total q (16*N) with t|t
    · have d : 8*N*b/q ≤ 8*N/3-(q-3*b)/6 := by
        apply (div_le_iff₀ p).mpr
        linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t)]
      linarith only [r,d,l,le_max_right (0:ℝ) ((11*N/2-a)/6)]
    have e : 8*N*b/q ≤ b/2 := by
      apply (div_le_iff₀ p).mpr
      linarith only [mul_le_mul_of_nonneg_right t (x.trans g)]
    linarith only [r,e,x,le_max_left (0:ℝ) ((11*N/2-a)/6)]
  have d : 8*N*b/q ≤ 8*N/3 := by
    apply (div_le_iff₀ p).mpr
    linarith only [mul_le_mul_of_nonneg_left h x]
  unfold slack
  linarith only [r,d,le_max_left (0:ℝ) ((11*N/2-a)/6)]

lemma higher (p : 0 < q) (l : 0 ≤ b) (g : b ≤ N/4)
    (f : 11*N ≤ 8*(a+b)) (h : a ≤ q) :
    2*N*b/q ≤ 16*b/9 := by
  apply (div_le_iff₀ p).mpr
  linarith only [mul_le_mul_of_nonneg_right (show 9*N ≤ 8*q by linarith only [g,h,f]) l]

lemma shift_line {t : ℕ} (pos : 0 < t) (s : Lines a w) :
    left t a + 5/4 ≤ w + (a-2^t)/3 := by
  obtain _|t := t
  · omega
  have h := (s t).2
  unfold left right at *
  rw [Nat.cast_succ,pow_succ]
  linarith only [h]

lemma high_line {t : ℕ} (s : Lines a w) :
    right t a + 5/4 ≤ w - max 0 ((11*2^t/8-a)/6) := by
  obtain ⟨h,k⟩ := s t
  unfold left right at *
  rw [le_sub_iff_add_le,add_max]
  exact max_le (by linarith only [k]) (by linarith only [h])


end Frankl.BinaryGap
