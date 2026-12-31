module

public import Frankl.PairThreeExterior

/-!
# An almost sharp cost bound for the tight cut
-/

@[expose] public section
namespace Frankl.PairThree
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma Chosen.pay_at (c : Chosen V A f D U i E) (b : z ≤ 24) (price : ∀ k ∈ U, z ≤ f k) :
    z*rim (V.erase i) E +
    (1-deficit V U f)*bonus (V.erase i) U E ≤ cash (V.erase i) E f := by
  have v (k) (a : k ∈ V.erase i) : 0 ≤ imbalance (V.erase i) E k :=
    positive c.tight.cut.fit c.tight.cut.rises a
  have u : z*(∑ k ∈ U, imbalance (V.erase i) E k) ≤
      ∑ k ∈ U, imbalance (V.erase i) E k * f k := by
    rw [mul_sum]
    exact sum_le_sum fun k a => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (price k a) (v k (c.sub a))
  have g : (25-deficit V U f)*bonus (V.erase i) U E ≤
      ∑ k ∈ V.erase i \ U, imbalance (V.erase i) E k * f k := by
    unfold bonus
    rw [mul_sum]
    refine sum_le_sum fun k a => ?_
    obtain ⟨l,h⟩ := mem_sdiff.mp a
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (c.fixed_lower
      (mem_sdiff.mpr ⟨mem_of_mem_erase l,h⟩)) (v k l)
  have q : bonus (V.erase i) U E + (∑ k ∈ U, imbalance (V.erase i) E k) =
      rim (V.erase i) E := (sum_sdiff c.sub).trans (entries _ _)
  change z * rim _ _ + _ ≤ ∑ k ∈ V.erase i, imbalance (V.erase i) E k * f k
  rw [← q,← sum_sdiff c.sub (f:=fun k => imbalance (V.erase i) E k * f k)]
  linarith only [g,u,mul_le_mul_of_nonneg_right b (bonus_pos c.tight.cut U)]

lemma Chosen.pay (c : Chosen V A f D U i E) :
    (24-deficit V U f/12-11/4*bonus (V.erase i) U E)*rim (V.erase i) E +
    (1-deficit V U f)*bonus (V.erase i) U E ≤ cash (V.erase i) E f :=
  c.pay_at (by linarith only [c.positive_gap,bonus_pos c.tight.cut U]) fun _ h => c.exterior h

theorem Chosen.paid (c : Chosen V A f D U i E) :
    24*rim (V.erase i) E - deficit V U f/40 ≤ cash (V.erase i) E f := by
  have b := bonus_pos c.tight.cut U
  have r := c.side_rim
  linarith only [c.pay,mul_le_mul_of_nonneg_right r b,mul_le_mul_of_nonneg_right c.gap_small b,
    mul_le_mul_of_nonneg_right r c.positive_gap.le,c.positive_gap,b]


end Frankl.PairThree
