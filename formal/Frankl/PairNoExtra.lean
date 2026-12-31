module

public import Frankl.PairNonempty

/-!
# Extremality rules out even one row in the zero section of the triple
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

def AtLeast (V : Finset α) (A : CubeFamily α) : Prop :=
  ⌊target*2^#V⌋₊ ≤ #A

omit [DecidableEq α] in
lemma AtLeast.bound (j : AtLeast V A) :
    target * 2^#V < (#A:ℝ)+1 := by
  apply lt_of_lt_of_le (Nat.lt_floor_add_one _)
  exact add_le_add_left (Nat.cast_le.mpr j) _

lemma AtLeast.close (j : AtLeast V A) (a : i ∈ V) :
    2*lack V A - 1/2^#(V.erase i) < 2*(1-target) := by
  have e : (2:ℝ)^#V = 2^#(V.erase i)*2 := by
    rw [← pow_succ,card_erase_add_one a]
  have b := j.bound
  rw [e] at b
  unfold lack QuarterFC.level
  rw [e]
  field_simp
  linarith only [b]

lemma one_more (c : Chosen V A f D U i E) (j : AtLeast V A) :
    lack (V.erase i) E - hole U D/4 - 1/2^#(V.erase i) < 7/4-2*target := by
  linarith only [j.close c.mem,c.stack_size,lack_mono V c.inside_stack]

theorem no_extra (c : Chosen V A f D U i E) (j : AtLeast V A) :
    hole U D = 0 := by
  apply le_antisymm _ c.initial.1
  by_contra! h
  obtain ⟨a,b⟩ := trace_cost c h
  have d := subtract_profile c.tight.profile (shrink_profile c.profile)
    (by linarith only [c.side_low,c.tiny])
  have k := subtract_profile d (point_profile #(V.erase i)) (by linarith only [a,c.side_low,c.tiny])
  have g := below_crossing k (one_more c j).le
  have z : 100*lack (V.erase i) E ≤ 24*rim (V.erase i) E+12*edge U D+74*hole U D := by
    linarith only [a,b,g]
  linarith only [z,c.gap_cost,c.paid,c.edge_seven,c.cost c.high_floor,c.positive_gap]


end Frankl.PairMorphology
