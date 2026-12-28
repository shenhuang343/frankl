module

public import Frankl.TraceTotals

/-!
# Coding tests by equal-sized subsets of a common set of points
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V W : Finset α} {i j : α}
  {β : Type*} {S : Finset β}


variable {r : ℕ} {D : β → CubeFamily α}

omit [DecidableEq α] in
lemma tag_names (h : #S ≤ (#W).choose r) :
    ∃ f : β → Finset α, (∀ i ∈ S, f i ⊆ W ∧ #(f i) = r) ∧ Set.InjOn f S := by
  classical
  have l : Fintype.card ↥S ≤ Fintype.card ↥(powersetCard r W) := by
    simpa only [Fintype.card_coe,card_powersetCard] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le l
  let f (i : β) := if u : i ∈ S then (e ⟨i,u⟩).val else ∅
  refine ⟨f,fun i hi => ?_,fun i hi j hj eq => ?_⟩
  · rw [← mem_powersetCard]
    simpa only [f,dite_eq_left hi] using (e ⟨i,hi⟩).property
  have k : (e ⟨i,hi⟩).val = (e ⟨j,hj⟩).val := by
    simpa only [f,dite_eq_left (show i ∈ S from hi),dite_eq_left (show j ∈ S from hj)] using eq
  exact congrArg Subtype.val (e.injective (Subtype.ext k))

lemma heavy_rising (W : Finset α) (r : ℕ) : Rising W (W.powerset.filter (r < #·)) := by
  intro X x i u
  obtain ⟨a,b⟩ := mem_filter.mp x
  exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset u (mem_powerset.mp a)),
    b.trans_le (card_le_card (subset_insert i X))⟩

theorem middle_tags (p : 0 < r) (h : #S ≤ (#W).choose r) :
    ∃ (D : β → CubeFamily α) (G : CubeFamily α), Traces S W D G ∧ ∀ i ∈ S, #(D i) = 1 := by
  obtain ⟨f,b,t⟩ := tag_names h
  let D := fun i => ({f i} : CubeFamily α)
  let G := W.powerset.filter (r < #·)
  refine ⟨D,G,⟨filter_subset ..,by simp [G],heavy_rising W r,fun i u => ?_,
    fun i u => ?_,fun i u => ?_,fun i _ => ?_,?_⟩,fun _ _ => card_singleton _⟩
  · exact singleton_subset_iff.mpr (mem_powerset.mpr (b _ u).1)
  · intro e
    have l := (b _ u).2
    rw [← mem_singleton.mp e,card_empty] at l
    omega
  · apply disjoint_singleton_left.mpr
    intro x
    exact (mem_filter.mp x).2.ne (b _ u).2.symm
  · simp [D,LocalWeights.Joined]
  intro i u j v d X x Y y
  rw [mem_singleton.mp x,mem_singleton.mp y]
  obtain ⟨a,m⟩ := b i u
  obtain ⟨k,n⟩ := b j v
  refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset a k),?_⟩
  by_contra! l
  have s : f i = f i ∪ f j := eq_of_subset_of_card_le subset_union_left (l.trans m.ge)
  have w : f j = f i ∪ f j := eq_of_subset_of_card_le subset_union_right (l.trans n.ge)
  exact d (t u v (s.trans w.symm))

end Frankl.SmallExtension
