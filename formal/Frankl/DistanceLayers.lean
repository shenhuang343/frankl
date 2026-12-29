module

public import Frankl.DirectedCover

/-!
# A directed cover of radius twice its price, with a shorter exceptional case
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {M : α → α → ℝ} {a : ℕ}

theorem close_targets (Z : Finset α) (h : 0 < a)
    (l : ∀ i ∈ V, #(sites V M i a) ≤ a → ∃ j ∈ sites V M i a, j ∈ Z) :
    ∃ S ⊆ V, (a+1) * #S ≤ #V ∧
      ∀ i ∈ V, (∃ j ∈ sites V M i a, j ∈ Z) ∨ (∃ j ∈ sites V M i (2*a), j ∈ S) := by
  obtain ⟨S,b,g,w⟩ := few_uncovered V M a
  refine ⟨S,b,g,fun i x => or_iff_not_imp_right.mpr fun t => ?_⟩
  let T := sites V M i a
  let U := missedSites V M S a
  have z : T ⊆ V := sites_in x M a
  have m : T ⊆ U := by
    intro j p
    refine missed_iff.mpr ⟨z p,fun k d v => t ⟨k,?_,v⟩⟩
    rw [two_mul]
    exact sites_add p d
  have d := few_paths_closed h m (fun j f => w j (z f))
  have r (j : α) (p : j ∈ T) : sites V M j a ⊆ T := sites_closed d p a
  by_contra q
  have e (j : α) (p : j ∈ T) : a < #(sites V M j a) := by
    by_contra! v
    obtain ⟨k,f,u⟩ := l _ (z p) v
    exact q ⟨k,r _ p f,u⟩
  obtain ⟨j,p,f⟩ := many_predecessors ⟨i,starts ..⟩ r e
  exact f.not_ge ((card_le_card (filter_subset_filter _ m)).trans (w j (z p)))


end Frankl.FiniteThreshold
