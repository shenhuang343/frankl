module

public import Frankl.LocalRows

/-!
# The threshold is unchanged by allowing independent row weights
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β] [Fintype σ] [DecidableEq σ] {r : ℕ}
  (p : LocalRows r ι α β σ) (a : ℕ)

lemma LocalRows.total (x : α × Box σ (a+1)) :
    (∑ j ∈ p.used a with p.pin a j=x,
      FactorCosts.price (p.val a ∘ p.pin a) (p.take a j)) < p.val a x := by
  have e (j : ι × Box σ a) (h : j ∈ (p.used a).filter fun i => p.pin a i=x) :
      FactorCosts.price (p.val a ∘ p.pin a) (p.take a j) = p.val a x*p.cost j.1 := by
    rw [p.price_eq,(mem_filter.mp h).2]
  rw [sum_congr rfl e,←mul_sum]
  apply mul_lt_of_lt_one_right (layer_pos p.pos x.2)
  apply lt_of_le_of_lt _ (p.cheap x.1)
  refine sum_le_sum_of_injOn Prod.fst (p.pin_inj a x) ?_
    (fun _ _ => le_rfl) (fun i _ _ => p.cost_nonneg i)
  intro i h
  obtain ⟨j,j',rfl⟩ := mem_image.mp h
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp j').1).2,
    congrArg Prod.fst (mem_filter.mp j').2⟩

noncomputable def LocalRows.table : Table r (ι × Box σ a) (α × Box σ (a+1)) (β × Box σ a) where
  pt := p.pin a
  line := p.row a
  live := p.used a
  w := p.val a
  pos := fun x => layer_pos p.pos x.2
  menu := p.take a
  size := p.row_card a
  choice := by
    intro j
    obtain ⟨w,g,v⟩ := p.choice j.1
    refine ⟨w.image _,?_,?_⟩
    · intro i h
      obtain ⟨k,k',rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,g k'⟩
    · intro i h
      obtain ⟨k,k',rfl⟩ := mem_image.mp h
      exact ⟨Prod.ext (v k k').1 rfl,fun e => (v k k').2 (congrArg Prod.fst e)⟩
  cheap := p.total a

variable [Fintype α] [Fintype β] {v : ℝ}

include p in
theorem LocalRows.bound (z : 0 < r) (d : 0 ≤ v) (u : v ∈ upperBounds (nonFCMeans r)) :
    (Fintype.card β:ℝ)*((r:ℝ)+1) ≤ v*Fintype.card α := by
  apply box_limit (d:=Fintype.card σ)
  intro a
  have m := (p.table a).bound z d u
  rw [Fintype.card_prod,Fintype.card_prod,box_card,box_card] at m
  push_cast at m
  rwa [mul_right_comm,← mul_assoc v] at m

include p in
lemma LocalRows.mean_le (z : 2 ≤ r) [Nonempty α] :
    (Fintype.card β:ℝ)*((r:ℝ)+1)/Fintype.card α ≤ threshold r := by
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=α))]
  exact p.bound (by omega) (zero_le_one.trans (sup_one z)) (sup_is_bound z)

end Frankl.FiniteThreshold
