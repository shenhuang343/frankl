module

public import Frankl.RoundShare

/-!
# Effective approximation by a finite set of possible charges
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r M a t : ℕ} {q B : ℝ}

def gridValues (r M : ℕ) : Set ℝ :=
  {v | v=0 ∨ ∃ (ι α β σ : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (_ : Fintype α) (_ : DecidableEq α) (_ : Nonempty α)
    (_ : Fintype β) (_ : DecidableEq β) (_ : Fintype σ) (_ : DecidableEq σ)
    (p : LocalRows r ι α β σ), p.grid M ∧
    v=Fintype.card β*((r:ℝ)+1)/Fintype.card α}

noncomputable def gridMean (r M : ℕ) := sSup (gridValues r M)

lemma grid_subset (r M : ℕ) : gridValues r M ⊆ localValues r := by
  rintro _ (e|⟨ι,α,β,σ,i,j,k,l,n,b,o,s,u,p,_,e⟩)
  · exact Or.inl e
  exact Or.inr ⟨ι,α,β,σ,i,j,k,l,n,b,o,s,u,p,e⟩

lemma grid_covers (h : 2 ≤ r) (c : Common q r) (g : den r * (q * B) ≤ M) :
    values r B ⊆ gridValues r M := by
  rintro _ (e|⟨ι,α,β,i,j,k,l,n,b,o,p,u,e⟩)
  · exact Or.inl e
  let a := p.independent
  refine Or.inr ⟨ι,α,β,α,i,j,k,l,n,b,o,k,l,a.reduced,?_,e⟩
  exact a.reduced.round_share (w:=p.w) h c a.reduced_efficient (fun _ => rfl)
    (fun x => ⟨p.pos x,u x⟩) g

lemma grid_sandwich (h : 2 ≤ r) (c : Common q r) (g : den r * (q * B) ≤ M) :
    approx r B ≤ gridMean r M ∧ gridMean r M ≤ threshold r := by
  have u : threshold r ∈ upperBounds (gridValues r M) :=
    fun _ v => local_upper h (grid_subset _ _ v)
  exact ⟨csSup_le ⟨0,Or.inl rfl⟩ (fun _ x => le_csSup ⟨_,u⟩ (grid_covers h c g x)),
    csSup_le ⟨0,Or.inl rfl⟩ u⟩

theorem grid_accuracy (h : 2 ≤ r) (c : Common q r) (z : 0 < a) (e : a ≤ 2^t)
    (g : den r * (q * ceiling r a t q) ≤ M) :
    gridMean r M ≤ threshold r ∧
      threshold r ≤ gridMean r M+(den r / r+2*((r:ℝ)+1))/a := by
  obtain ⟨b,d⟩ := grid_sandwich h c g
  exact ⟨d,(approximation h c z e).2.trans (add_le_add_left b _)⟩

open Filter Topology

theorem grid_limit (h : 2 ≤ r) :
    Tendsto (gridMean r) atTop (𝓝 (threshold r)) := by
  obtain ⟨q,c⟩ := common_exists r
  rw [Metric.tendsto_nhds]
  intro ε u
  obtain ⟨B,_,e⟩ := arbitrary_accuracy h u
  obtain ⟨N,n⟩ := exists_nat_gt (den r * (q * B))
  refine eventually_atTop.mpr ⟨N,fun M m => ?_⟩
  obtain ⟨b,d⟩ := grid_sandwich h c (n.le.trans (Nat.cast_le.mpr m))
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr d)]
  linarith only [b,e]

end Frankl.FiniteThreshold
