module

public import Frankl.PairLowCharge

/-!
# The exact obstruction inequality is necessary at the maximum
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

lemma part_zero (c : Chosen V A f D U i E) (a : AtLeast V A) (hj : j ∈ U) (v : Side V A j G) :
    PairThree.portion (U.erase j) G f {i} ≤ 0 := by
  let y := lack (U.erase j) (part (U.erase j) {i} G)
  have b := c.part_bound v (singleton_subset_iff.mpr c.fixed)
  rw [card_singleton,Nat.cast_one] at b
  have z := part_cut (erase_subset_erase j c.support.sub) v.cut {i}
  have h := (ratio_two c.sub c.two c.tight.cut).1
  have u : y ≤ 11/100 := by
    linarith only [c.critical hj v,h,no_residue c a,tiny_bonus c a,c.side_high]
  rcases le_total y (1/12) with l|l
  · linarith only [b,(lack_bounds z.fit).1,z.profile.before l]
  linarith only [b,(z.profile.after l (by linarith only [u])).1,u]

lemma full_rate (c : Chosen V A f D U i E) (a : AtLeast V A) (hj : j ∈ U) :
    24-deficit V U f/12 ≤ f j := by
  have g := c.rate hj (le_refl (0:ℝ)) (fun _ v => by simpa using part_zero c a hj v)
  simpa using g

theorem strict_charge (c : Chosen V A f D U i E) (a : AtLeast V A) :
    charge (V.erase i) (V.erase i \ U) E < 100*lack (V.erase i) E := by
  have t := c.pay_at (z:=24-deficit V U f/12) (by linarith only [c.positive_gap])
    fun _ h => full_rate c a h
  change 24*rim (V.erase i) E + bonus (V.erase i) U E < _
  linarith only [t,c.gap_cost,mul_le_mul_of_nonneg_right c.side_rim c.positive_gap.le,
    mul_le_mul_of_nonneg_right (tiny_bonus c a) c.positive_gap.le,c.positive_gap]


end Frankl.PairMorphology
