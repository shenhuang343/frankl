module

public import Frankl.KeepPositions

/-!
# The number of payments is bounded solely by the uniformity
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β] {r : ℕ}
  (p : LocalRows r ι α β σ)

noncomputable def LocalRows.menu' (i : ι) := if i ∈ p.live then p.fav i
    else p.keep.filter (fun j => p.line j=p.line i)

lemma LocalRows.menu'_valid (i : ι) :
    (p.menu' i).Nonempty ∧ p.menu' i ⊆ p.keep ∧
    ∀ j ∈ p.menu' i, p.line j=p.line i ∧ j ≠ i := by
  by_cases h : i ∈ p.live
  · rw [menu',ite_eq_left h]
    refine ⟨(p.fav_valid i).1,subset_biUnion_of_mem p.fav h,fun j a => ?_⟩
    obtain ⟨o,v⟩ := mem_erase.mp ((p.fav_valid i).2.1 a)
    exact ⟨(mem_filter.mp v).2,o⟩
  rw [menu',ite_eq_right h]
  refine ⟨?_,filter_subset ..,fun j a =>
    ⟨(mem_filter.mp a).2,fun e => h (e ▸ p.before (mem_filter.mp a).1)⟩⟩
  obtain ⟨j,a⟩ := (p.choice i).1
  obtain ⟨k,b⟩ := (p.fav_valid j).1
  exact ⟨k,mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,(p.choice i).2.1 a,b⟩,
    (mem_filter.mp (mem_of_mem_erase ((p.fav_valid j).2.1 b))).2.trans
      ((p.choice i).2.2 j a).1⟩⟩

noncomputable def LocalRows.reduced : LocalRows r ι α β σ where
  pt := p.pt
  line := p.line
  live := p.keep
  slot := p.slot
  w := p.w
  pos := p.pos
  menu := p.menu'
  size := p.size
  choice := p.menu'_valid
  cheap := by
    intro x
    refine lt_of_le_of_lt ?_ (p.cheap x)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ p.before)
      (fun i _ _ => p.cost_nonneg i))
    refine sum_le_sum fun i h => ?_
    rw [menu',ite_eq_left (p.before (mem_filter.mp h).1)]
    exact div_le_div_of_nonneg_right (p.fav_valid i).2.2 (p.pos _).le

def LocalRows.efficient := ∀ i ∈ p.live, 1 < den r * p.cost i

lemma LocalRows.reduced_efficient : p.reduced.efficient := by
  intro i h
  change i ∈ p.keep at h
  change 1 < den r * (FactorCosts.price (p.w ∘ p.slot) (p.menu' i) / p.w (p.slot i))
  rw [menu',ite_eq_left (p.before h),←mul_div_assoc,one_lt_div (p.pos _)]
  exact p.fav_lower i h

lemma LocalRows.degree (z : 2 ≤ r) (g : p.efficient) (x : α) :
    (#(p.live.filter fun i => p.pt i=x):ℝ) < den r := by
  have d := den_pos (show 0 < r by omega)
  have t := mul_lt_mul_of_pos_left (p.cheap x) d
  rw [mul_one,mul_sum] at t
  refine lt_of_le_of_lt ?_ t
  have b : (#(p.live.filter fun i => p.pt i=x):ℝ) =
      ∑ _i ∈ p.live.filter (fun i => p.pt i=x), (1:ℝ) := by simp
  rw [b]
  exact sum_le_sum fun i h => (g i (mem_filter.mp h).1).le


end Frankl.FiniteThreshold
