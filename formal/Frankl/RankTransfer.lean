module

public import Frankl.WeightSecants

/-!
# A half logarithm of gain when the cone multiplier increases
-/

@[expose] public section
namespace Frankl.ConeGap
open Finset LocalWeights AverageGap Real CommonBinary UnionImage

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {x w : ℝ} {u v : ℕ}

lemma log_tick (lo : 3 ≤ x) : (lg (x+1) - lg x)/2 ≤ 1/(x+1) := by
  have p : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) p.ne',show (x+1)/x-1 = 1/x by field_simp; ring] at h
  unfold lg
  rw [← sub_div, div_right_comm]
  apply (div_le_iff₀ ln).mpr
  apply le_trans (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  nlinarith [log_two_gt_d9]

noncomputable def line (r : ℕ) (x : ℝ) : ℝ := r+1 - 2^r/x

lemma tick (lo : 3 ≤ x) (r : ℕ) :
    ∃ s, line r x + (lg (x+1) - lg x)/2 ≤ line s (x+1) := by
  have p : 0 < x := by linarith
  have grow := add_le_add_right (log_tick lo) (line r x)
  rcases le_total x ((2:ℝ)^r) with s|s
  · refine ⟨r,grow.trans ?_⟩
    unfold line
    field_simp
    linarith only [s]
  refine ⟨r+1,grow.trans ?_⟩
  unfold line
  rw [pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right s (show 0 ≤ x-1 by linarith),
    show 0 ≤ (2:ℝ)^r by positivity]

lemma transfer (lo : 3 ≤ u) (ord : u ≤ v)
    (budget : ∀ r, line r v ≤ w) (r : ℕ) :
    line r u + (lg v - lg u)/2 ≤ w := by
  suffices ∃ s, line r u + (lg v - lg u)/2 ≤ line s v by
    obtain ⟨s,h⟩ := this
    exact h.trans (budget s)
  clear budget
  induction v, ord using Nat.le_induction with
  | base => exact ⟨r,by simp⟩
  | @succ k le ih =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨t,a⟩ := tick (x:=k) (by exact_mod_cast lo.trans le) s
    refine ⟨t,?_⟩
    rw [Nat.cast_succ]
    linarith only [h,a]



/-- The rising-interval bound with any certified multiplier of the cone. -/
theorem cone_rank (p : P ⊆ V.powerset) (cl : Joined P)
    (limit : v*#(cone V P) ≤ #P*2^#V) (r : ℕ) :
    #P * (r+1) * v ≤ ((∑ X ∈ P, #X) + Frankl.F #P) * v + #P * 2^r := by
  obtain ⟨f,a⟩ := rise p cl Subset.rfl
  have j := (Nat.mul_le_mul_left v a.intervals).trans limit
  have total := sum_le_sum (s:=P) (fun X x => linear_row a x r)
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← sum_mul,← mul_sum] at total
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^#V)
  calc
    _ = #P * ((r+1)*2^#V) * v := by ring
    _ ≤ _ := Nat.mul_le_mul_right v total
    _ ≤ _ := by
      have a₁ := Nat.mul_le_mul_right (2^#V * v) a.cost
      have a₂ := Nat.mul_le_mul_right (2^r) j
      nlinarith only [a₁,a₂]

lemma real_rank (p : P ⊆ V.powerset) (cl : Joined P)
    (limit : v*#(cone V P) ≤ #P*2^#V) (pv : 0 < v) (pos : 0 < #P) (r : ℕ) :
    line r v ≤ (mass P + Frankl.F #P) / #P := by
  have u : (#P:ℝ)*(r+1)*v ≤ (mass P + Frankl.F #P)*v + #P*2^r := by
    unfold mass
    exact_mod_cast cone_rank p cl limit r
  have : 0 < (v:ℝ) := by exact_mod_cast pv
  have : 0 < (#P:ℝ) := by exact_mod_cast pos
  unfold line
  field_simp
  linarith only [u]


end Frankl.ConeGap
