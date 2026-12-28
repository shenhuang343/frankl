module

public import Frankl.UniformFailure

/-!
# A strict solution of the restricted equalities on seven points
-/

@[expose] public section
namespace Frankl.Restricted
open Finset LocalWeights StopEvents Classes SingleFace

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- The equations use weighted frequencies, with a budget of at most one. -/
def Equalities (V : Finset α) (P : CubeFamily α) : Prop :=
  ∃ y : α → ℝ, 0 ≤ y ∧ ∑ j ∈ V, y j < 1 ∧ ∀ i ∈ V,
    let B := model V (event V P i)
    ∑ j ∈ V, y j * (#(B.filter (j ∈ ·)):ℝ) = (#B:ℝ)/2

lemma event_size (hi : i ∈ V) (P : CubeFamily α) :
    #(model V (event V P i)) + #(event V P i) = 2^#V := by
  have k := card_sdiff_add_card_eq_card (dual_cube V (event V P i))
  rw [card_powerset] at k
  have j : #(dual V (event V P i)) = #(event V P i) :=
    card_image_of_injOn (dual_inj (event_fit hi P))
  rw [← j]
  exact k

theorem equality_from_integer {v : α → ℕ} {D : ℕ} (d : 0 < D)
    (e : ∀ i ∈ V, netScore V P v i =
      (D:ℤ)*((2:ℤ)^#V-#(event V P i))) : Equalities V P := by
  let R := (D:ℝ) + ∑ j ∈ V, (v j : ℝ)
  have a : 0 < R := by unfold R; positivity
  refine ⟨fun j => v j/R,fun j => div_nonneg (Nat.cast_nonneg _) a.le,?_,?_⟩
  · rw [← sum_div,div_lt_iff₀ a,one_mul]
    exact lt_add_of_pos_left _ (by exact_mod_cast d)
  intro i hi
  let B := model V (event V P i)
  have k : (#B:ℝ)+#(event V P i) = 2^#V := by exact_mod_cast event_size hi P
  have g : score V (fun j => (v j : ℝ)) B = (D:ℝ)*#B := by
    rw [← standard hi,e _ hi]
    push_cast
    rw [← k,add_sub_cancel_right]
  simp only [score,mark_eq,mul_sub,sum_sub_distrib,← sum_mul] at g
  change ∑ j ∈ V, (v j : ℝ)/R * (#(B.filter (j ∈ ·)):ℝ) = (#B:ℝ)/2
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [div_eq_iff a.ne']
  have l : ∑ j ∈ V, (v j : ℝ) * (2 * (#(B.filter (j ∈ ·)):ℝ)) =
      2 * ∑ j ∈ V, (v j : ℝ) * (#(B.filter (j ∈ ·)):ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [l] at g
  unfold R
  linarith only [g]

def eqWeights : ℕ → ℕ
  | 1 | 2 => 72376046
  | 3 => 65818647
  | 4 => 64264016
  | 5 => 68078427
  | 6 => 45597843
  | 7 => 43172736
  | _ => 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma equal_table : ∀ i ∈ seven, netScore seven blocks eqWeights i =
      (162809:ℤ)*((2:ℤ)^#seven-#(event seven blocks i)) := by decide +kernel

theorem simultaneous : Pass seven blocks ∧ Equalities seven blocks ∧ ¬FC seven blocks :=
  ⟨passes,equality_from_integer (v:=eqWeights) (D:=162809) (by decide) equal_table,failed⟩

end Frankl.Restricted
