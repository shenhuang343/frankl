module

public import Frankl.PairThreeCharge

/-!
# Lower bounds on all weights from the three fixed positions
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

theorem Chosen.rate (c : Chosen V A f D U i E) (hj : j ∈ U) (u₀ : 0 ≤ r)
    (k : ∀ G, Side V A j G → portion (U.erase j) G f {i} ≤ 66*r) :
    24 - deficit V U f/12 - 11/4*r ≤ f j := by
  have h := c.support.sub hj
  apply c.weights.raise h
  intro G v
  have b := c.exterior_test hj v (k G v)
  unfold net at b
  have u : lack (V.erase j) G ≤ 1/4 := by
    linarith only [v.upper.trans (c.raise47 j h)]
  have l := c.positive_gap.le
  linarith only [b,mul_le_mul_of_nonneg_right u l,mul_nonneg v.pos l,mul_nonneg v.pos u₀]

theorem Chosen.exterior (c : Chosen V A f D U i E) (hj : j ∈ U) :
    24 - deficit V U f/12 - 11/4*bonus (V.erase i) U E ≤ f j :=
  c.rate hj (bonus_pos c.tight.cut U) fun _ v => c.special_part hj v

lemma Core.fixed_lower (c : Core V A f D U) (hj : j ∈ V \ U) :
    25-deficit V U f ≤ f j := by
  have a : ∑ k ∈ (V \ U).erase j, f k ≤ ∑ _ ∈ (V \ U).erase j, (25:ℝ) :=
    sum_le_sum fun k hk => c.weights.upper (mem_sdiff.mp (mem_of_mem_erase hk)).1
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hj,c.count] at a
  norm_num at a
  unfold deficit
  linarith only [a,sum_erase_add (V \ U) f hj]


end Frankl.PairThree
