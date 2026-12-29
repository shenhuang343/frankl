module

public import Frankl.FifthGrid

/-!
# Affine estimates for the trace term in the final comparison
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {x y z m N L U a b i p q r s t d u v : ℝ}

noncomputable def terms (m N x z : ℝ) :=
  2*z*(lg z-lg x)+2*m*(lg x-lg m)-m*(lg N-lg m)

lemma chord_log (h : 0 < m) (l : 0 < L) (w : L < U) (a₀ : L*m ≤ x) (b₀ : x ≤ U*m)
    (first : p*L+q ≤ lg L) (last : p*U+q ≤ lg U) : p*x+q*m ≤ m*(lg x-lg m) := by
  let A := (U*m-x)/(U-L)
  let B := (x-L*m)/(U-L)
  have n := sub_pos.mpr w
  have u₀ : 0 < x := (mul_pos l h).trans_le a₀
  have low : 0 ≤ A := div_nonneg (sub_nonneg.mpr b₀) n.le
  have high : 0 ≤ B := div_nonneg (sub_nonneg.mpr a₀) n.le
  have j : A+B=m := by unfold A B;field_simp;ring
  have k : A*L+B*U=x := by unfold A B;field_simp;ring
  have e := AverageGap.secant h l (l.trans w) first last low high j k
  rw [show lg (x/m)=lg x-lg m by unfold lg;rw [log_div u₀.ne' h.ne',sub_div]] at e
  linarith only [e,congrArg (fun s => p*s) k,congrArg (fun s => q*s) j]

lemma support_line (h : 0 < x) (k : 0 < z) (j : 0 < i) (v : a ≤ lg i) :
    (a+144269/100000)*z-14427/10000*i*x ≤ z*(lg z-lg x) := by
  have g := tangent k (mul_pos j h)
  rw [log_prod j h] at g
  linarith only [g,mul_le_mul_of_nonneg_left v k.le,
    mul_le_mul_of_nonneg_left ell_range.1 k.le,
    mul_le_mul_of_nonneg_left ell_range.2 (mul_pos j h).le]

lemma upper_line (h : 0 < m) (k : 0 < N) (j : 0 < d) (v : lg d ≤ b) :
    m*(lg N-lg m) ≤ (b-144269/100000)*m+(14427/10000)/d*N := by
  have g := tangent (mul_pos j h) k
  rw [log_prod j h] at g
  apply le_of_mul_le_mul_left _ j
  rw [mul_add d,← mul_assoc d ((14427/10000)/d),mul_div_cancel₀ _ j.ne']
  linarith only [g,mul_le_mul_of_nonneg_left v (mul_pos j h).le,
    mul_le_mul_of_nonneg_left ell_range.1 (mul_pos j h).le,
    mul_le_mul_of_nonneg_left ell_range.2 k.le]

def Flat (L U p q r s : ℝ) : Prop :=
  ∀ {m N x z : ℝ}, 0 < m → 0 < N → x ≤ z → L*m ≤ x → x ≤ U*m →
    0 < x ∧ p*x+q*z+r*N+s*m ≤ terms m N x z



theorem build_flat (l : 0 < L) (w : L < U) (j : 0 < i) (k : 0 < d)
    (left : lg (1/L) ≤ u) (right : lg (1/U) ≤ v) (h : a ≤ lg i) (t : lg d ≤ b)
    (zline : q ≤ 2*(a+144269/100000)) (dline : r ≤ -(14427/10000)/d)
    (first : (p+2*(14427/10000)*i)*L+s+b-144269/100000 ≤ -2*u)
    (last : (p+2*(14427/10000)*i)*U+s+b-144269/100000 ≤ -2*v) :
    Flat L U p q r s := by
  intro m N x z p₀ q₀ xy lo hi
  have xpos := (mul_pos l p₀).trans_le lo
  have zpos := xpos.trans_le xy
  rw [inv_lg] at left right
  have f := chord_log (p:=(p+2*(14427/10000)*i)/2) (q:=(s+b-144269/100000)/2)
    p₀ l w lo hi (by linarith only [first,left]) (by linarith only [last,right])
  refine ⟨xpos,?_⟩
  rw [neg_div] at dline
  unfold terms
  linarith only [f,support_line xpos zpos j h,upper_line p₀ q₀ k t,
    mul_le_mul_of_nonneg_right zline zpos.le,mul_le_mul_of_nonneg_right dline q₀.le]


end Frankl.WeightedGap
