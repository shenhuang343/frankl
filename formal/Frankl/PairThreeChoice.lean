module

public import Frankl.PairThreeSetup

/-!
# A fixed direction with the largest weight deficit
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

structure Chosen (V : Finset α) (A : CubeFamily α) (f : α → ℝ) (D : CubeFamily α)
    (U : Finset α) (i : α) (E : CubeFamily α) : Prop extends Core V A f D U where
  fixed : i ∈ V \ U
  worst : deficit V U f ≤ 3*(25-f i)
  tight : Tight V A f i E

theorem Core.choose (c : Core V A f D U) : ∃ i E, Chosen V A f D U i E := by
  have n : (V \ U).Nonempty := card_pos.mp (by rw [c.count];decide)
  obtain ⟨i,hi,a⟩ := exists_min_image (V \ U) f n
  obtain ⟨E,e⟩ := c.weights.tight (mem_sdiff.mp hi).1
  exact ⟨i,E,c,hi,c.sum_bound (fun j hj => sub_le_sub_left (a j hj) _),e⟩

lemma Chosen.mem (c : Chosen V A f D U i E) : i ∈ V := (mem_sdiff.mp c.fixed).1
lemma Chosen.off (c : Chosen V A f D U i E) : i ∉ U := (mem_sdiff.mp c.fixed).2

lemma Chosen.less (c : Chosen V A f D U i E) : f i < 25 := by
  linarith only [c.worst,c.positive_gap]

lemma Chosen.low (c : Chosen V A f D U i E) : 1/20 < lack (V.erase i) E :=
  c.tight.large c.less c.min22 steep22

lemma Chosen.high (c : Chosen V A f D U i E) :
    lack (V.erase i) E ≤ 31/512+hole U D/4 :=
  c.tight.upper.trans (c.v_cap c.fixed)

lemma Chosen.weak_gap (c : Chosen V A f D U i E) : deficit V U f ≤ 9/5 := by
  linarith only [c.worst,c.fixed122 c.support i c.fixed]

lemma Chosen.initial_hole (c : Chosen V A f D U i E) : hole U D ≤ 9/550 := by
  have a := c.cost c.min22
  have b := c.profile.tiny (by linarith only [c.initial.2])
  have k : hole U D ≤ 1/24 := by linarith only [a,b,c.weak_gap]
  linarith only [a,c.weak_gap,x_five c.profile k]

lemma Chosen.gap_cost (c : Chosen V A f D U i E) :
    deficit V U f ≤ 100*lack (V.erase i) E-cash (V.erase i) E f := by
  linarith only [c.worst,c.tight.shortfall,
    mul_nonneg c.tight.pos (sub_nonneg.mpr c.less.le)]

lemma Chosen.hole_bound (c : Chosen V A f D U i E) : hole U D ≤ 3/500 := by
  have a : lack (V.erase i) E ≤ 13/200 := by linarith only [c.high,c.initial_hole]
  have g := c.tight.profile.before (by linarith only [a])
  have e := c.tight.toSide.cost c.min22
  linarith only [a,g,e,c.gap_cost,c.cost c.min22,
    x_six c.profile (by linarith only [c.initial_hole])]


end Frankl.PairThree
