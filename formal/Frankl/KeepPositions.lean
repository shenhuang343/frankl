module

public import Frankl.MinimumShare

/-!
# Restricting the table to positions used in minimizing choices
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β] {r : ℕ}
  (p : LocalRows r ι α β σ)

def LocalRows.group (y : β) := p.live.filter fun i => p.line i=y

noncomputable def LocalRows.fav (i : ι) :=
  petal (p.w ∘ p.slot) ((p.group (p.line i)).erase i)

noncomputable def LocalRows.keep := p.live.biUnion p.fav

lemma LocalRows.group_bound (y : β) : #(p.group y) ≤ r+1 := by
  rw [← p.size y]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

lemma LocalRows.offer_at (i : ι) : p.menu i ⊆ (p.group (p.line i)).erase i := by
  intro j h
  obtain ⟨_,m,e⟩ := p.choice i
  exact mem_erase.mpr ⟨(e j h).2,mem_filter.mpr ⟨m h,(e j h).1⟩⟩

lemma LocalRows.fav_valid (i : ι) :
    (p.fav i).Nonempty ∧ p.fav i ⊆ (p.group (p.line i)).erase i ∧
      FactorCosts.price (p.w ∘ p.slot) (p.fav i) ≤
      FactorCosts.price (p.w ∘ p.slot) (p.menu i) := by
  have s := p.offer_at i
  have n := (p.choice i).1
  have a := optimal (p.w ∘ p.slot) (n.mono s)
  exact ⟨a.2.1,a.1,a.2.2 _ s n⟩

lemma LocalRows.before : p.keep ⊆ p.live := by
  intro i h
  obtain ⟨j,_,t⟩ := mem_biUnion.mp h
  exact (mem_filter.mp (mem_of_mem_erase ((p.fav_valid j).2.1 t))).1

lemma LocalRows.afford (i : ι) (h : i ∈ p.live) : p.cost i < 1 := by
  exact (single_le_sum (f:=p.cost) (fun j _ => p.cost_nonneg j)
    (mem_filter.mpr ⟨h,rfl⟩ : i ∈ p.live.filter fun j => p.pt j = p.pt i)).trans_lt
    (p.cheap (p.pt i))

lemma LocalRows.fav_lt (x : β) (i : ι) (h : i ∈ p.group x) :
    rate (p.w ∘ p.slot) ((p.group x).erase i) < p.w (p.slot i) := by
  obtain ⟨a,rfl⟩ := mem_filter.mp h
  exact (p.fav_valid i).2.2.trans_lt ((div_lt_one (p.pos _)).mp (p.afford i a))

lemma LocalRows.group_lower (x : β) (i : ι) (h : i ∈ p.group x) : 3 ≤ #(p.group x) := by
  have a : 2 ≤ #(p.group x) := by
    obtain ⟨j,b⟩ := (p.fav_valid i).1
    obtain ⟨m,g⟩ := mem_erase.mp ((p.fav_valid i).2.1 b)
    rw [(mem_filter.mp h).2] at g
    exact one_lt_card.mpr ⟨_,g,_,h,m⟩
  obtain ⟨S,j,f⟩ := core_exists a (p.w ∘ p.slot)
  have t := f.at_least_two (p.fav_lt x) a
  have m := card_le_card (insert_subset f.center f.inside)
  rw [card_insert_of_notMem f.outside] at m
  omega

lemma LocalRows.fav_lower (i : ι) (h : i ∈ p.keep) :
    p.w (p.slot i) < den r * FactorCosts.price (p.w ∘ p.slot) (p.fav i) := by
  obtain ⟨j,hj,t⟩ := mem_biUnion.mp h
  let U := p.group (p.line j)
  have ju : j ∈ U := mem_filter.mpr ⟨hj,rfl⟩
  have iu : i ∈ U := mem_of_mem_erase ((p.fav_valid j).2.1 t)
  have a : 3 ≤ #U := p.group_lower _ j ju
  have b : #U ≤ r+1 := p.group_bound _
  have g : ∀ i ∈ U, 0 < (p.w ∘ p.slot) i := fun _ _ => p.pos _
  have e := chosen_share (r:=#U-1) (U:=U) (by omega) (by omega) g (p.fav_lt _) ju t
  rw [fav,(mem_filter.mp iu).2]
  refine e.trans_le (mul_le_mul_of_nonneg_right (den_mono (by omega)) ?_)
  exact price_nonneg (fun _ => (p.pos _).le) _

end Frankl.FiniteThreshold
