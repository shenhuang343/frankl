module

public import Frankl.PairCompleteStack

/-!
# Residual boundary slack and the two other fixed directions
-/

@[expose] public section
namespace Frankl.PairMorphology
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma small_slack (p : Admissible x s) (l : 15/256 ≤ x) (h : x ≤ 31/512) :
    100*x-24*s ≤ 1/128 := by
  rcases le_total x (23/384) with a|a
  · linarith only [a,small_flat p l (by linarith only [h])]
  have b := four_doubles p (by linarith only [l]) (by linarith only [h])
  linarith only [x_five b (by linarith only [a]),h]

lemma side_slack (c : Chosen V A f D U i E) (j : AtLeast V A) :
    100*lack (V.erase i) E - 24*rim (V.erase i) E ≤ 1/128 :=
  small_slack c.tight.profile c.side_low.le (by linarith only [no_extra c j,c.high])

lemma tiny_deficit (c : Chosen V A f D U i E) (j : AtLeast V A) :
    deficit V U f ≤ 9/1000 := by
  linarith only [side_slack c j,c.paid,c.gap_cost]

theorem tiny_bonus (c : Chosen V A f D U i E) (j : AtLeast V A) :
    bonus (V.erase i) U E ≤ 3/100 := by
  have a := bonus_pos c.tight.cut U
  have b := c.side_rim
  linarith only [side_slack c j,c.pay,c.gap_cost,mul_le_mul_of_nonneg_right b a,
    mul_le_mul_of_nonneg_right (tiny_deficit c j) a,
    mul_le_mul_of_nonneg_right b c.positive_gap.le,c.positive_gap]


end Frankl.PairMorphology
