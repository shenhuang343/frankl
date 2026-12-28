module

public import Frankl.LinkSplit

/-!
# The loss when one more set has to be hit
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def miss (A : CubeFamily α) (W : Finset α) := A.filter (fun X => Disjoint X W)

lemma miss_fit (a : A ⊆ V.powerset) : miss A W ⊆ (V \ W).powerset := by
  intro X x
  obtain ⟨u,r⟩ := mem_filter.mp x
  exact mem_powerset.mpr (subset_sdiff.mpr ⟨mem_powerset.mp (a u),r⟩)

lemma charge_loss (r : Rising V A) (a : A ⊆ V.powerset) (s : W ⊆ V) (h : j ∈ W) :
    #(miss A W) * 2^(#W-1) ≤ #(A.filter (j ∉ ·)) := by
  have d : Disjoint (V \ W) (W.erase j) :=
    disjoint_left.mpr fun _ b c => (mem_sdiff.mp b).2 (mem_of_mem_erase c)
  rw [← card_erase_of_mem h,← card_powerset,
    ← box_card d (miss_fit a) (Subset.rfl : (W.erase j).powerset ⊆ _)]
  apply card_le_card
  intro T t
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim t
  obtain ⟨f,g⟩ := mem_filter.mp x
  obtain ⟨l,z⟩ := subset_erase.mp (mem_powerset.mp y)
  refine mem_filter.mpr ⟨upward r f subset_union_left
    (union_subset (mem_powerset.mp (a f)) (l.trans s)),?_⟩
  exact fun b => (mem_union.mp b).elim (fun w => disjoint_left.mp g w h) z

lemma nonneg_mark (r : Rising V A) (a : A ⊆ V.powerset) (h : j ∈ V) :
    0 ≤ mark j A := by
  rw [← edges h a r]
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma loss_bound (r : Rising V A) (a : A ⊆ V.powerset) (s : W ⊆ V) (h : j ∈ W) :
    (2:ℝ)^#W * #(miss A W) ≤ #A - mark j A := by
  have v : (#(miss A W):ℝ) * 2^(#W-1) ≤ #(A.filter (j ∉ ·)) := by
    exact_mod_cast charge_loss r a s h
  have z : (#(A.filter (j ∈ ·)):ℝ) + #(A.filter (j ∉ ·)) = #A := by
    exact_mod_cast card_filter_add_card_filter_not (s:=A) (fun X => j ∈ X)
  have x : 0 < #W := card_pos.mpr ⟨j,h⟩
  rw [mark_eq,show (2:ℝ)^#W = 2^(#W-1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel x]]
  linarith only [v,z]

lemma hit_remove (V W : Finset α) (P : CubeFamily α) :
    hit V (insert W P) = hit V P \ miss (hit V P) W := by
  ext X
  simp only [hit_mem,mem_sdiff,miss,mem_filter,hit_mem,forall_mem_insert]
  tauto

lemma loss_identity (h : j ∈ W) :
    mark j (hit V (insert W P)) = mark j (hit V P) + #(miss (hit V P) W) := by
  rw [hit_remove]
  have y := sum_sdiff (filter_subset (fun X => Disjoint X W) (hit V P))
    (f:=fun X => if j ∈ X then (1:ℝ) else -1)
  change mark j (hit V P \ miss (hit V P) W) + mark j (miss (hit V P) W) = mark j (hit V P) at y
  have u : mark j (miss (hit V P) W) = -(#(miss (hit V P) W):ℝ) := by
    have t : ((miss (hit V P) W).filter (j ∈ ·)) = ∅ := by
      refine eq_empty_of_forall_notMem fun X x => ?_
      obtain ⟨a,b⟩ := mem_filter.mp x
      exact disjoint_left.mp (mem_filter.mp a).2 b h
    simp [mark_eq,t]
  linarith only [u,y]

end Frankl.FactorCosts
