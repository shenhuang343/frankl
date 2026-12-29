module

public import Frankl.PriceClosure

/-!
# The threshold is the minimum point cap for one superadditive price function
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


abbrev UnitShare := Set.Ico (0:ℝ) 1

noncomputable def cash (t : UnitShare) := t.val

variable {r : ℕ} {v : ℝ}

lemma cash_feeds {ι α β σ : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [DecidableEq β] (p : LocalRows r ι α β σ) : Feeds cash p := by
  let l (i : ι) : UnitShare := if h : i ∈ p.live then ⟨p.cost i,p.cost_nonneg i,p.afford i h⟩
    else ⟨0,le_rfl,zero_lt_one⟩
  have e (i : ι) (h : i ∈ p.live) : cash (l i)=p.cost i := by simp only [l,dite_eq_left h,cash]
  refine ⟨l,fun i h => (e i h).ge,fun x => ?_⟩
  rw [sum_congr rfl (fun i b => e i (mem_filter.mp b).1)]
  exact p.cheap x

lemma cash_limits (h : 2 ≤ r) : Limits r cash (threshold r) := by
  intro ι α β σ _ _ _ _ _ _ _ _ _ p _
  exact p.bound (by omega) (zero_le_one.trans (sup_one h)) (sup_is_bound h)

lemma cash_lower (h : 2 ≤ r) (u : Limits r cash v) (a : 0 ≤ v) : threshold r ≤ v := by
  apply (local_exact h).2
  rintro _ (rfl|⟨ι,α,β,σ,_,_,_,_,_,_,_,_,_,p,rfl⟩)
  · exact a
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=α))]
  exact u p (cash_feeds p)

theorem scalar_minimum (h : 2 ≤ r) :
    IsLeast {v | ∃ g, SuperPrice r cash g v} (threshold r) := by
  have l : ∀ t, 0 ≤ cash t := fun t => t.property.1
  have u : ∀ t, cash t < 1 := fun t => t.property.2
  refine ⟨(super_iff l u).mp (cash_limits h),?_⟩
  rintro d ⟨g,p⟩
  have a := p.1 _ le_rfl zero_lt_one
  exact cash_lower h (limits_of_price (price_of_super l u p)) (a.1.trans a.2)

end Frankl.FiniteThreshold
