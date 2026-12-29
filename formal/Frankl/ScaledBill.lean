module

public import Frankl.SectionMoments

/-!
# Clearing the common denominator of the face test
-/

@[expose] public section
namespace Frankl.FinerFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma unscale {M n s t d x y : ℝ} (m : 0 < M) (u : 0 ≤ n)
    (k : Shape ((M-n)/M) (s/M) (t/M^2) d)
    (l : 17*M ≤ 60*x) (v : x ≤ M-n)
    (price : (7/40*M + max (17/40*M) x - (M-n)/2)*s+t/2 ≤ y)
    (base : 11/24*M*s ≤ y) : (7/40*M+x)*n ≤ y := by
  have a : 17/60 ≤ x/M := (le_div_iff₀ m).mpr (by linarith only [l])
  have b : x/M ≤ (M-n)/M := div_le_div_of_nonneg_right v m.le
  have c : (M-n)/M ≤ 1 := (div_le_iff₀ m).mpr (by linarith only [u])
  have e : max (17/40) (x/M) = max (17/40*M) x / M := by
    rcases le_total x (17/40*M) with w|w
    · rw [max_eq_left ((div_le_iff₀ m).mpr w),max_eq_left w,mul_div_cancel_right₀ _ m.ne']
    rw [max_eq_right ((le_div_iff₀ m).mpr w),max_eq_right w]
  have z := estimate k a b c (y:=y/M^2) (by
    rw [e]
    field_simp
    rw [show 17*M/40 = 17/40*M by ring]
    linarith only [price]) (by
      field_simp
      linarith only [base])
  field_simp at z
  linarith only [z]

theorem scaled (a : A ⊆ V.powerset) (r : Rising V A) (v : V.Nonempty)
    {x : ℝ} (lo : 17*(2:ℝ)^#V ≤ 60*x) (h : x ≤ (2:ℝ)^#V - #A)
    (q : α → ℝ) (w : ∀ j ∈ V,
      7/40*2^#V + max (17/40*2^#V) x - (2^#V - #A)/2 + mark j A/2 ≤ q j)
    (floor : ∀ j ∈ V, 11/24*2^#V ≤ q j) :
    (7/40*2^#V+x)*#A ≤ cost V q A := by
  obtain ⟨d,k⟩ := cube_shape a r v
  rw [cost_eq a r,score]
  refine unscale (by positivity) (Nat.cast_nonneg _) k lo h ?_ ?_
  · rw [total,second,mul_sum,sum_div,← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (w j hj) (mark_nonneg a r hj))
  rw [total,mul_sum]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (floor j hj) (mark_nonneg a r hj)

end Frankl.FinerFC
