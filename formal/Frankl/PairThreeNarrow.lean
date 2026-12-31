module

public import Frankl.PairThreeStack

/-!
# Bounds for a tight auxiliary cut and the remaining omissions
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

lemma Chosen.side_low (c : Chosen V A f D U i E) :
    15/256 < lack (V.erase i) E :=
  c.tight.large c.less c.high_floor steep47

lemma Chosen.side_high (c : Chosen V A f D U i E) :
    lack (V.erase i) E ≤ 1/16 := by
  linarith only [c.high,c.hole_bound]

lemma Chosen.edge_seven (c : Chosen V A f D U i E) : 7*hole U D ≤ edge U D :=
  x_seven c.profile (by linarith only [c.hole_bound])

lemma Chosen.gap_high (c : Chosen V A f D U i E) :
    deficit V U f ≤ 100*(31/512+hole U D/4)-47/8 := by
  have v := small_flat c.tight.profile c.side_low.le c.side_high
  linarith only [c.gap_cost,c.tight.toSide.cost c.high_floor,v,c.high]

theorem Chosen.tiny (c : Chosen V A f D U i E) : hole U D ≤ 3/2000 := by
  linarith only [c.gap_high,c.cost c.high_floor,c.edge_seven]

lemma Chosen.gap_small (c : Chosen V A f D U i E) : deficit V U f ≤ 23/100 := by
  linarith only [c.gap_high,c.tiny]

lemma Chosen.side_rim (c : Chosen V A f D U i E) : rim (V.erase i) E ≤ 13/50 := by
  linarith only [c.high,c.tiny,c.tight.toSide.cost c.high_floor,c.tight.shortfall_pos c.less]

noncomputable abbrev residue (V : Finset α) (A D : CubeFamily α) (i : α) (E : CubeFamily α) :=
  16*(lack V A-lack V (combined V D i E))

lemma Chosen.rest (c : Chosen V A f D U i E) : residue V A D i E ≤ 1/48 := by
  unfold residue
  linarith only [c.enough.small,c.stack_size,c.side_low,c.tiny]

lemma Chosen.plus_rest (c : Chosen V A f D U i E) :
    lack (V.erase i) E + residue V A D i E ≤ 1/12 := by
  linarith only [c.rest,c.side_high]

lemma Chosen.four_rest (c : Chosen V A f D U i E) :
    4*lack (V.erase i) E + residue V A D i E ≤ 53/200 := by
  linarith only [c.rest,c.high,c.tiny]

lemma Chosen.near_limit (c : Chosen V A f D U i E) (a : Reached V A) :
    lack (V.erase i) E - hole U D/4 ≤ 7/4-2*target := by
  linarith only [a.omitted,c.stack_size,lack_mono V c.inside_stack]


end Frankl.PairThree
