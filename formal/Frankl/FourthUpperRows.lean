module

public import Frankl.FourthLowerRows

/-!
# Normalized excess estimates from the rows meeting the tested direction
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D R : CubeFamily α} {F G : α → CubeFamily α}

omit [DecidableEq α] in
lemma level_mono (V : Finset α) (w : A ⊆ D) : level V A ≤ level V D :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card w)) (by positivity)

lemma Upper.joint (p : Upper V A R D G) (w : S ⊆ V) :
    ∑ i ∈ S, (excess D A G i/2^#V-(level V D-level V R)) ≤
      (level V D-level V A)-(level V D-level V R) := by
  have a := p.excess_sum w
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at a
  have m : (0:ℝ) < 2^#V := by positivity
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div]
  unfold level
  field_simp
  linarith only [a]

lemma Upper.above (p : Upper V A R D G) (hi : i ∈ V) :
    excess D A G i/2^#V ≤ (level V D-level V R)+(level V D-direction V D i)/2 := by
  have a := p.single hi
  have b : (#(withoutCol A i):ℝ) ≤ #(withoutCol D i) :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (p.inside.trans p.up)))
  rw [mark_without D i] at b
  have m : (0:ℝ) < 2^#V := by positivity
  unfold level direction
  field_simp
  linarith only [a,b]

lemma Upper.lower (p : Upper V A R D G) (d : D ⊆ V.powerset) (hi : i ∈ V) :
    -(1/2) ≤ excess D A G i/2^#V := by
  have a := p.below hi
  have b : (#(withoutCol D i):ℝ) ≤ #(withoutCol V.powerset i) :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ d))
  rw [mark_without V.powerset,cube_mark hi,card_powerset] at b
  push_cast at b
  have m : (0:ℝ) < 2^#V := by positivity
  rw [le_div_iff₀ m]
  linarith only [a,b]

lemma Upper.adjacent (p : Upper V A R D G) (d : D ⊆ V.powerset) (hi : i ∈ V)
    (hj : j ∈ V.erase i) :
    2*(excess D A G i/2^#V)+excess D A G j/2^#V ≤
      3/4-direction V D i-direction V D j/2+3*(level V D-level V R)/2 := by
  have m : (0:ℝ) < 2^#V := by positivity
  unfold level direction
  field_simp
  linarith only [p.pair d hi (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm]


end Frankl.QuarterFC
