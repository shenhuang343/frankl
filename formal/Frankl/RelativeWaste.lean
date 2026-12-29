module

public import Frankl.DistanceLayers

/-!
# Relative slack in small reachable sets
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {q : ℝ} {A₀ : α → α → ℝ} {y : α → ℝ} {s : ℕ}

noncomputable def surplus (V : Finset α) (N : α → α → ℝ) (y : α → ℝ) (H : ℝ) :=
  V.filter fun i => y i ≤ H*(y i-applyTo V N y i)

lemma surplus_reached {R D : ℝ} {a : ℕ} (g : Rows V A₀ y D q R) (x : i ∈ V)
    (h : #(sites V A₀ i a) ≤ a) :
    ∃ j ∈ sites V A₀ i a, j ∈ surplus V A₀ y ((3*q)^a) := by
  have f : ∀ l ∈ sites V A₀ i a, ∀ j ∈ V, 0 < A₀ l j → j ∈ sites V A₀ i a := by
    intro l u j hj b
    exact short_closed h ▸ (show j ∈ nextSet V A₀ (sites V A₀ i a) from
      next_iff.mpr (Or.inr ⟨l,u,hj,b⟩))
  obtain ⟨j,k,p⟩ := relative_waste ⟨i,starts V A₀ i a⟩ h (sites_in x A₀ a) g.denom g.exact
    g.entries g.positive g.unity g.strict f
  exact ⟨j,k,mem_filter.mpr ⟨sites_in x A₀ a k,p⟩⟩

end Frankl.FiniteThreshold
