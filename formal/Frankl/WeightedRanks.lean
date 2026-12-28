module

public import Frankl.WeightedMatch

/-!
# Rank tails under arbitrary nonnegative increasing real weights
-/
@[expose] public section
noncomputable section
namespace Frankl.RankMatching
open Finset LocalWeights StoppedFibre RankBoundary

variable {α : Type*} [DecidableEq α] {P H : CubeFamily α} {V : Finset α}
variable {w : Finset α → ℝ}

omit [DecidableEq α] in
lemma integrate_upper (lo : ∀ X ∈ H, 0 ≤ w X)
    (inc : ∀ Y ∈ H, ∀ X ∈ H, Y ⊆ X → w Y ≤ w X)
    (f : Finset α → ℝ) (good : ∀ T, Upper H T → 0 ≤ ∑ X ∈ T, f X) :
    0 ≤ ∑ X ∈ H, w X * f X := by
  have h := integrate_levels H w (fun X => -f X) lo (fun _ x => single_le_sum lo x)
    (sum_nonneg lo) (le_refl (0:ℝ))
  simp only [mul_neg,sum_neg_distrib,mul_zero,neg_nonpos] at h
  apply h
  intro r _ _
  apply good
  refine ⟨filter_subset _ _,?_⟩
  intro Y y X x u
  obtain ⟨a,b⟩ := mem_filter.mp y
  exact mem_filter.mpr ⟨x,b.trans (inc Y a X x u)⟩

theorem weighted_tail (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H)
    (lo : ∀ X ∈ H, 0 ≤ w X)
    (inc : ∀ Y ∈ H, ∀ X ∈ H, Y ⊆ X → w Y ≤ w X)
    {k : ℕ} (hk : k ≤ #V) :
    ((k:ℝ)*↑(Nat.choose #V k))*(∑ X ∈ tail H k, w X) ≤
      (∑ l ∈ Icc k #V, (Nat.choose #V l:ℝ)) *
        ∑ X ∈ tail H k, w X * (2*(#X:ℝ)-#V) := by
  let a := (k:ℝ)*↑(Nat.choose #V k)
  let b := ∑ l ∈ Icc k #V, (Nat.choose #V l:ℝ)
  have sub : tail H k ⊆ H := filter_subset _ _
  have good (T) (up : Upper (tail H k) T) :
      0 ≤ ∑ X ∈ T, (b * (2*(#X:ℝ)-#V) - a) := by
    have u := StopRanks.compare s (up.1.trans (sub.trans h))
      (preserved (stable_tail st k) up) hk
    have same : tail T k = T :=
      filter_eq_self.mpr fun _ x => (mem_filter.mp (up.1 x)).2
    rw [same] at u
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm (#T:ℝ),sub_nonneg]
    unfold a b
    exact_mod_cast u
  have m := integrate_upper (w:=w) (H:=tail H k)
    (fun _ x => lo _ (sub x)) (fun _ y _ x => inc _ (sub y) _ (sub x)) _ good
  simp only [mul_sub,mul_left_comm (w _) b,mul_comm (w _) a,sum_sub_distrib,
    ← mul_sum,sub_nonneg] at m
  simpa only [mul_sub, sum_sub_distrib] using m

end Frankl.RankMatching
