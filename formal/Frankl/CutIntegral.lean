module

public import Frankl.IncidenceCover

/-!
# From a cut bound to a quadratic estimate on functions of small support
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {M : α → α → ℝ} {f : α → ℝ} {b d : ℝ}

noncomputable def weightOut (V S : Finset α) (M : α → α → ℝ) :=
  ∑ i ∈ V, ∑ j ∈ V, if j ∉ S ∧ i ∈ S then M i j else 0

def BoundCuts (V : Finset α) (M : α → α → ℝ) (b : ℝ) :=
  ∀ S ⊆ V, 2*#S ≤ #V → b*#S ≤ weightOut V S M

noncomputable def variation (V : Finset α) (M : α → α → ℝ) (f : α → ℝ) :=
  ∑ i ∈ V, ∑ j ∈ V, M i j * max (f i^2-f j^2) 0

noncomputable def dirichlet (V : Finset α) (M : α → α → ℝ) (f : α → ℝ) :=
  ∑ i ∈ V, ∑ j ∈ V, M i j * (f i-f j)^2

lemma varied (z : BoundCuts V M b) (s : 2*#(V.filter fun i => f i ≠ 0) ≤ #V) :
    b*squares f V ≤ variation V M f := by
  obtain ⟨T,u,g,j,t⟩ := positive_steps V (fun i => f i ^ 2) (fun _ _ => sq_nonneg _)
  have m : ∑ r ∈ T, u r * weightOut V (band V f r) M = variation V M f := by
    simp only [variation,weightOut,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← t k hk i hi,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [band,mem_filter,hk,hi,true_and,mul_ite,mul_zero,mul_comm]
  rw [← m,← weighted_count (Subset.rfl : V ⊆ V) j,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have c : band V f r ⊆ V.filter fun i => f i ≠ 0 := by
    intro i h
    obtain ⟨v,u⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨v,fun l => (g _ hr).1.not_ge ?_⟩
    simpa [l] using u
  rw [inter_eq_right.mpr (show band V f r ⊆ V from filter_subset ..),mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (z _ (filter_subset ..) ((Nat.mul_le_mul_left _ (card_le_card c)).trans s)) (g r hr).2

omit [DecidableEq α] in
lemma variation_symm (p : SelfAdjointOn V M) (f : α → ℝ) :
    variation V M f =
      ∑ i ∈ V, ∑ j ∈ V, M i j*max (f j^2-f i^2) 0 := by
  rw [variation,sum_comm]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [p i hi j hj]

lemma young_cut (b d x y : ℝ) :
    4*d*b*(max (x^2-y^2) 0 + max (y^2-x^2) 0) ≤
      4*d^2*(x-y)^2+2*b^2*(x^2+y^2) := by
  rcases le_total (x^2) (y^2) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    linarith only [sq_nonneg (2*d*(y-x)-b*(x+y)),sq_nonneg (b*(x-y))]
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  linarith only [sq_nonneg (2*d*(x-y)-b*(x+y)),sq_nonneg (b*(x-y))]

omit [DecidableEq α] in
lemma weighted_ends (p : SelfAdjointOn V M) (w : ∀ i ∈ V, ∑ j ∈ V, M i j ≤ d)
    (f : α → ℝ) :
    ∑ i ∈ V, ∑ j ∈ V, M i j*(f i^2+f j^2) ≤ 2*d*squares f V := by
  have m : ∑ i ∈ V, ∑ j ∈ V, M i j*f j^2 =
      ∑ i ∈ V, ∑ j ∈ V, M i j*f i^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [p i hi j hj]
  simp only [mul_add,sum_add_distrib]
  rw [m,← two_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  rw [squares,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (w i hi) (sq_nonneg _)



omit [DecidableEq α] in
lemma weighted_variation (p : SelfAdjointOn V M)
    (m : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ M i j)
    (w : ∀ i ∈ V, ∑ j ∈ V, M i j ≤ d) (f : α → ℝ) (b : ℝ) :
    8*d*b*variation V M f ≤ 4*d^2*dirichlet V M f+4*b^2*d*squares f V := by
  have k :
      4*d*b*(variation V M f+∑ i ∈ V, ∑ j ∈ V, M i j*max (f j^2-f i^2) 0) ≤
       4*d^2*dirichlet V M f + 2*b^2*∑ i ∈ V, ∑ j ∈ V, M i j*(f i^2+f j^2) := by
    simp only [variation,dirichlet,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    linarith only [mul_le_mul_of_nonneg_left (young_cut b d (f i) (f j)) (m i hi j hj)]
  rw [← variation_symm p] at k
  linarith only [k,mul_le_mul_of_nonneg_left (weighted_ends p w f)
    (show 0 ≤ 2*b^2 by positivity)]

lemma support_gap (p : SelfAdjointOn V M) (m : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ M i j)
    (w : ∀ i ∈ V, ∑ j ∈ V, M i j ≤ d) (g : 0 < d) (r : 0 ≤ b)
    (z : BoundCuts V M b) (s : 2*#(V.filter fun i => f i ≠ 0) ≤ #V) :
    b^2*squares f V ≤ d*dirichlet V M f := by
  have y := mul_le_mul_of_nonneg_left (varied z s) (mul_nonneg g.le r)
  apply le_of_mul_le_mul_left _ g
  linarith only [y,weighted_variation p m w f b]


end Frankl.DegreeBound
