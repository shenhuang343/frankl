module

public import Frankl.DenseShadow
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A split cost with a partial logarithmic correction
-/

@[expose] public section
namespace Frankl.MinimumShadow
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b q t : ℝ}

lemma log_short (h : 0 ≤ t) (u : 3*t ≤ 1) :
    (1+3*t/8)*log (1+t) ≤ t := by
  let f := fun x : ℝ => x/(1+3*x/8)-log (1+x)
  have d (x : ℝ) (p : 0 ≤ x) :
      HasDerivAt f (1/(1+3*x/8)^2-1/(1+x)) x := by
    have y := hasDerivAt_id' x
    have z := (y.const_mul 3).div_const 8
    convert (y.div (z.const_add 1) (by dsimp; positivity)).sub
      ((y.const_add 1).log (by dsimp; positivity)) using 1
    ring
  have mono : MonotoneOn f (Set.Icc 0 (1/3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (d x hx.1).continuousAt.continuousWithinAt
    · exact fun x hx => (d x (interior_subset hx).1).differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨lo,hi⟩ := Set.mem_Icc.mp (interior_subset hx)
    rw [(d x lo).deriv,sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [lo,mul_le_mul_of_nonneg_left hi lo]
  have e := mono (show (0:ℝ) ∈ Set.Icc 0 (1/3) by norm_num) ⟨h,by linarith⟩ h
  simp only [f,zero_div,add_zero,log_one,sub_zero,sub_nonneg] at e
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp e

lemma scaled (p : 0 < b) (s : 3*b ≤ q) :
    (q+3*b/8)*(lg (q+b)-lg q) ≤ 13/9*b := by
  have v : 0 < q := by linarith
  have j : 3*(b/q) ≤ 1 := by rw [← mul_div_assoc];exact (div_le_iff₀ v).mpr (by linarith)
  have h := log_short (by positivity) j
  rw [show 1+b/q=(q+b)/q by field_simp,log_div (by positivity) v.ne'] at h
  have m := mul_le_mul_of_nonneg_left h v.le
  rw [← mul_assoc,mul_add,mul_one,
    show q*(3*(b/q)/8) = 3*b/8 by field_simp,mul_div_cancel₀ _ v.ne'] at m
  unfold lg
  rw [← sub_div,← mul_div_assoc]
  apply (div_le_iff₀ ln).mpr
  have y : (9:ℝ)/13 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [m,mul_le_mul_of_nonneg_left y p.le]

lemma shift_ratio (h : 0 ≤ a) (p : 0 < b) (s : a ≤ q) (v : 0 < q) :
    a*(lg (a+b)-lg a) ≤ q*(lg (q+b)-lg q) := by
  rcases h.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg v.le (sub_nonneg.mpr
      (div_le_div_of_nonneg_right (log_le_log v (by linarith)) ln.le))
  have y := secant (a:=q-a) (b:=a) v (by norm_num) (by positivity)
    log_one' (le_refl (lg ((a+b)/a))) (by linarith) h.le (by ring)
    (show _ = q+b by field_simp;ring)
  unfold lg at *
  rw [log_div (by positivity) h.ne',log_div (by positivity) v.ne',sub_div,sub_div] at y
  linarith only [y]

lemma partial_charge (h : 0 ≤ a) (p : 0 < b) (s : a ≤ q) (v : 3*b ≤ q) :
    (a+b)*lg (a+b)-a*lg a ≤
      b*(3/8*lg q+5/8*lg (a+b)+13/9) := by
  have x := shift h p s
  have y := shift_ratio h p s (by linarith)
  have z := scaled p v
  linarith only [x,y,z]

lemma thin (n : ℕ) (m : ℝ) (h : 0 < m) (s : 25*m ≤ 2^n*2) :
    lg m+51/14 ≤ n := by
  have l : (25:ℝ) ≤ 2^(n+1)/m := (le_div_iff₀ h).mpr (by rwa [pow_succ])
  have u : lg 25 ≤ lg (2^(n+1)/m) :=
    div_le_div_of_nonneg_right (log_le_log (by norm_num) l) ln.le
  rw [log_width _ h,Nat.cast_add,Nat.cast_one] at u
  linarith only [log_twentyfive,u]

lemma upper_cost (p : B ⊆ V.powerset) (a : A ⊆ V.powerset) (j : Stable A B)
    (pos : 0 < #B) (d : ℕ) (dp : 0 < d) (s : d*#(cone V B) ≤ 2^#V) :
    ∃ q : ℝ, #A ≤ q ∧ (d:ℝ)*#B ≤ q ∧
      cost (dual V B) ≤ (#B:ℝ)*(#V-lg q) := by
  let v := max #A (d*#B)
  have w : #A ≤ v := le_max_left ..
  have x : d*#B ≤ v := le_max_right ..
  refine ⟨v,by exact_mod_cast w,by exact_mod_cast x,cost_log p j.1
    ((Nat.mul_pos dp pos).trans_le x) ?_⟩
  unfold v
  rcases le_total #A (d*#B) with t|t
  · rw [max_eq_right t,mul_comm d #B,mul_assoc]
    exact Nat.mul_le_mul_left _ s
  rw [max_eq_left t]
  exact UnionImage.stable j a p

end Frankl.MinimumShadow
