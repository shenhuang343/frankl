module

public import Frankl.LocalMean

/-!
# Equality of suprema for tables with a separate weight at each position
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β] {r : ℕ} (p : Table r ι α β)

def Table.independent : LocalRows r ι α β α where
  pt := p.pt
  line := p.line
  live := p.live
  slot := p.pt
  w := p.w
  pos := p.pos
  menu := p.menu
  size := p.size
  choice := p.choice
  cheap := by
    intro x
    have e (i : ι) (h : i ∈ p.live.filter fun j => p.pt j=x) :
        FactorCosts.price (p.w ∘ p.pt) (p.menu i)/p.w (p.pt i) =
          p.fee i/p.w x := by
      rw [(mem_filter.mp h).2]
      rfl
    rw [sum_congr rfl e,← sum_div,div_lt_one (p.pos x)]
    exact p.cheap x

def localValues (r : ℕ) : Set ℝ :=
  {v | v=0 ∨ ∃ (ι α β σ : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (_ : Fintype α) (_ : DecidableEq α) (_ : Nonempty α)
    (_ : Fintype β) (_ : DecidableEq β) (_ : Fintype σ) (_ : DecidableEq σ)
    (_ : LocalRows r ι α β σ),
    v=Fintype.card β*((r:ℝ)+1)/Fintype.card α}

lemma local_upper (h : 2 ≤ r) : threshold r ∈ upperBounds (localValues r) := by
  rintro _ (rfl|⟨ι,α,β,σ,_,_,_,_,_,_,_,_,_,q,rfl⟩)
  · exact zero_le_one.trans (sup_one h)
  exact q.mean_le h

lemma into_local (r : ℕ) (B : ℝ) : values r B ⊆ localValues r := by
  rintro _ (rfl|⟨ι,α,β,i,j,k,l,m,n,o,p,_,e⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨ι,α,β,α,i,j,k,l,m,n,o,k,l,p.independent,e⟩

theorem local_exact (h : 2 ≤ r) : IsLUB (localValues r) (threshold r) := by
  refine ⟨local_upper h,fun v b => ?_⟩
  by_contra! t
  obtain ⟨B,_,z⟩ := arbitrary_accuracy h (sub_pos.mpr t)
  have x : approx r B ≤ v :=
    csSup_le ⟨0,Or.inl rfl⟩ fun _ d => b (into_local r B d)
  linarith only [z,x]

end Frankl.FiniteThreshold
