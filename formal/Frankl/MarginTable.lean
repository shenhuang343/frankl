module

public import Frankl.RelativeSystems
public import Frankl.GridFeed

/-!
# Transporting the quantitative margin to a local table
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {C q : ℝ} {r a M : ℕ}

lemma relative_positive (h : 2 ≤ r) (b : Common q r) (a : ℕ) :
    0 < relativeFactor a q (den r) := by
  have u := den_gt h
  have v := b.1
  unfold relativeFactor costFactor
  positivity

lemma after_div {x y : ℝ} (z : 0 < x) (g : 0 < C) (l : x ≤ C*(x-y)) :
    1 ≤ C*(1-y/x) ∧ y/x < 1 := by
  refine ⟨?_,(div_lt_one z).mpr (sub_pos.mp (pos_of_mul_pos_right (z.trans_le l) g.le))⟩
  rw [← div_self z.ne',← sub_div,← mul_div_assoc,div_le_div_iff_of_pos_right z]
  exact l

theorem read_margin (p : P ⊆ V.powerset) (u : Uniform P r) (z : 0 < C)
    (h : Margin V P C) :
    ∃ e : LocalRows r (Inc V P) (↥V) (↥P) (↥V), ∀ x,
      1 ≤ C*(1-(∑ i ∈ e.live with e.pt i=x, e.cost i)) := by
  obtain ⟨c,W,l,w,b⟩ := h
  have m (x : ↥V) :
      (∑ i ∈ placed c V P with i.val.2=x,
        FactorCosts.price (fun j => w (original j)) (askAt c W i)/w (original i)) =
        spend P c W w x.val/w x.val := by
    rw [← spend_eq p l w x,sum_div]
    refine sum_congr rfl fun i a => ?_
    rw [original,(mem_filter.mp a).2]
  have t (x : ↥V) := after_div (b _ x.property).1 z (b _ x.property).2
  let e : LocalRows r (Inc V P) (↥V) (↥P) (↥V) :=
    { pt := fun j => j.val.2
      line := fun j => j.val.1
      live := placed c V P
      slot := fun j => j.val.2
      w := fun x => w x.val
      pos := fun x => (b _ x.property).1
      menu := askAt c W
      size := full_parts p u
      choice := ask_valid p l
      cheap := fun x => (m x).trans_lt (t x).2 }
  refine ⟨e,fun x => ?_⟩
  have k := (t x).1
  rw [←m x] at k
  exact k

variable {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β]
  (p : LocalRows r ι α β σ)

lemma LocalRows.fewer (x : α) :
    (∑ i ∈ p.reduced.live with p.reduced.pt i=x, p.reduced.cost i) ≤
      ∑ i ∈ p.live with p.pt i=x, p.cost i := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter (fun i => p.pt i=x) p.before)
    (fun i _ _ => p.cost_nonneg i))
  exact sum_le_sum fun i m => p.reduced_cost i (p.before (mem_filter.mp m).1)

end Frankl.FiniteThreshold
