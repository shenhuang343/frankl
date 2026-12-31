module

public import Frankl.PairNoExtra

/-!
# Equality in the count of the two compulsory sections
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

lemma crosses (c : Chosen V A f D U i E) :
    24*rim (V.erase i) E < 100*lack (V.erase i) E := by
  linarith only [c.gap_cost,c.paid,c.positive_gap]

lemma above_crossing (c : Chosen V A f D U i E) :
    7/4-2*target < lack (V.erase i) E := by
  by_contra! h
  exact (crosses c).not_ge (below_crossing c.tight.profile h)

omit [DecidableEq α] in
lemma full_of_limit (h : AtLeast V A) (b : A ⊆ B) (l : QuarterFC.level V B < target) :
    A = B := by
  apply eq_of_subset_of_card_le b
  rw [QuarterFC.level,div_lt_iff₀ (by positivity)] at l
  exact (Nat.le_floor l.le).trans h

theorem saturated (c : Chosen V A f D U i E) (j : AtLeast V A) :
    A = combined V D i E := by
  apply full_of_limit j c.inside_stack
  have s := c.stack_size
  rw [no_extra c j] at s
  unfold lack at s
  have b := above_crossing c
  unfold lack at b
  linarith only [s,b]

lemma no_residue (c : Chosen V A f D U i E) (j : AtLeast V A) :
    residue V A D i E = 0 := by
  rw [residue,saturated c j,sub_self,mul_zero]

lemma empty_zero (c : Chosen V A f D U i E) (j : AtLeast V A) : face₀ U D = ∅ := by
  have h := no_extra c j
  rw [hole,QuarterFC.level,div_eq_zero_iff] at h
  exact card_eq_zero.mp (Nat.cast_eq_zero.mp (h.resolve_right (by positivity)))


end Frankl.PairMorphology
