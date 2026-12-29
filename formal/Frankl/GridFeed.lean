module

public import Frankl.ScalarPrice

/-!
# Labeling by integer multiples of a fixed share
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β] {r : ℕ}
  (p : LocalRows r ι α β σ)
variable {M : ℕ}

noncomputable def tick (M : ℕ) (i : Fin M) := (i.val:ℝ)/M

lemma tick_pos (i : Fin M) : 0 ≤ tick M i := by unfold tick;positivity

lemma tick_lt (i : Fin M) : tick M i < 1 := by
  have t : (0:ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact (div_lt_one t).mpr (by exact_mod_cast i.isLt)

omit [DecidableEq α] in
lemma tick_sum (z : 0 < M) (S : Finset α) (l : α → Fin M) :
    (∑ i ∈ S, tick M (l i)) < 1 ↔ (∑ i ∈ S, (l i).val) < M := by
  have t : (0:ℝ) < M := by exact_mod_cast z
  simp only [tick,← sum_div,div_lt_one t,← Nat.cast_sum,Nat.cast_lt]

lemma LocalRows.reduced_cost (i : ι) (h : i ∈ p.live) : p.reduced.cost i ≤ p.cost i := by
  change FactorCosts.price (p.w ∘ p.slot) (p.menu' i)/p.w (p.slot i) ≤ _
  rw [menu',ite_eq_left h]
  exact div_le_div_of_nonneg_right (p.fav_valid i).2.2 (p.pos _).le

lemma LocalRows.grid_after (z : 0 < M) (h : Feeds (tick M) p) :
    p.reduced.grid M := by
  obtain ⟨l,a,b⟩ := h
  refine ⟨p.reduced_efficient,fun x => lt_of_le_of_lt ?_ ((tick_sum z _ l).mp (b x))⟩
  have n : p.reduced.live ⊆ p.live := p.before
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter
    (fun i => p.pt i=x) n) (fun _ _ _ => Nat.zero_le _))
  refine sum_le_sum fun i t => ?_
  have v := n (mem_filter.mp t).1
  have e := (p.reduced_cost i v).trans (a i v)
  rw [tick,le_div_iff₀ (by exact_mod_cast z),mul_comm] at e
  exact Nat.ceil_le.mpr e

lemma LocalRows.feed_grid (z : 0 < M) (g : p.grid M) : Feeds (tick M) p := by
  have t (i : ι) (h : i ∈ p.live) : p.label M i < M :=
    (single_le_sum (f:=p.label M) (fun _ _ => Nat.zero_le _)
      (show i ∈ p.live.filter (fun j => p.pt j=p.pt i) from mem_filter.mpr ⟨h,rfl⟩)).trans_lt
        (g.2 (p.pt i))
  let l (i : ι) := if h : i ∈ p.live then (⟨p.label M i,t i h⟩ : Fin M) else ⟨0,z⟩
  have e (i : ι) (h : i ∈ p.live) : (l i).val=p.label M i := by simp [l,h]
  refine ⟨l,fun i h => ?_,fun x => (tick_sum z _ l).mpr ?_⟩
  · rw [tick,e i h,le_div_iff₀ (by exact_mod_cast z),mul_comm]
    exact Nat.le_ceil _
  rw [sum_congr rfl (fun i h => e i (mem_filter.mp h).1)]
  exact g.2 x

end Frankl.FiniteThreshold
