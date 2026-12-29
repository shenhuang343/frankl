module

public import Frankl.GridValue

/-!
# Counting predecessors along shortest directed paths
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {M N : α → α → ℝ} {y : α → ℝ} {D q R : ℝ} {a s t : ℕ}

lemma sites_mono (h : s ≤ t) (b : i ∈ sites V M j s) : i ∈ sites V M j t := by
  induction t,h using Nat.le_induction with
  | base => exact b
  | succ _ _ ih => exact next_iff.mpr (Or.inl ih)

lemma sites_add {l : α} (h : j ∈ sites V M i s) (b : l ∈ sites V M j t) :
    l ∈ sites V M i (s+t) := by
  induction t generalizing l with
  | zero =>
    rw [sites,mem_singleton] at b
    exact b.symm ▸ h
  | succ t ih =>
    rw [Nat.add_succ]
    obtain a|⟨k,u,m,z⟩ := next_iff.mp b
    · exact next_iff.mpr (Or.inl (ih a))
    exact next_iff.mpr (Or.inr ⟨k,ih u,m,z⟩)

lemma sites_split {l : α} (h : l ∈ sites V M i (s+t)) :
    ∃ j ∈ sites V M i s, l ∈ sites V M j t := by
  induction t generalizing l with
  | zero => exact ⟨l,h,starts ..⟩
  | succ t ih =>
    rw [Nat.add_succ] at h
    obtain a|⟨k,u,m,z⟩ := next_iff.mp h
    · obtain ⟨j,v,w⟩ := ih a
      exact ⟨j,v,next_iff.mpr (Or.inl w)⟩
    obtain ⟨j,v,w⟩ := ih u
    exact ⟨j,v,next_iff.mpr (Or.inr ⟨k,w,m,z⟩)⟩


lemma sites_closed (h : nextSet V M S = S) (x : i ∈ S) (t : ℕ) :
    sites V M i t ⊆ S := by
  induction t with
  | zero => exact singleton_subset_iff.mpr x
  | succ t ih =>
    intro j y
    obtain z|⟨k,b,f,g⟩ := next_iff.mp y
    · exact ih z
    exact h ▸ (show j ∈ nextSet V M S from next_iff.mpr (Or.inr ⟨k,ih b,f,g⟩))

lemma path_count (h : j ∈ sites V M i s) (b : ∀ t < s, j ∉ sites V M i t) :
    s < #((sites V M i s).filter fun x => j ∈ sites V M x s) := by
  induction s generalizing i with
  | zero => exact card_pos.mpr ⟨i,mem_filter.mpr ⟨starts ..,h⟩⟩
  | succ s ih =>
    rw [Nat.add_comm] at h
    obtain ⟨k,d,w⟩ := sites_split h
    have p := ih w (fun t u g => b (1+t) (by omega) (sites_add d g))
    let L := (sites V M k s).filter fun x => j ∈ sites V M x s
    have m : i ∉ L := fun x => b s (by omega) (mem_filter.mp x).2
    have z : insert i L ⊆ (sites V M i (s+1)).filter (fun x => j ∈ sites V M x (s+1)) := by
      apply insert_subset
      · rw [Nat.add_comm]
        exact mem_filter.mpr ⟨starts ..,h⟩
      intro l a
      obtain ⟨e,f⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨sites_mono (by omega) (sites_add d e),
        sites_mono (by omega) f⟩
    have a := card_le_card z
    rw [card_insert_of_notMem m] at a
    exact lt_of_lt_of_le (Nat.succ_lt_succ p) a

lemma few_paths_closed (v : 0 < a) (x : sites V M i a ⊆ U)
    (h : ∀ j ∈ sites V M i a, #(U.filter fun l => j ∈ sites V M l a) ≤ a) :
    nextSet V M (sites V M i a) = sites V M i a := by
  obtain _|a := a
  · omega
  have b : sites V M i (a+1) = sites V M i a := by
    refine Subset.antisymm (fun j b => ?_) (fun _ w => sites_mono (by omega) w)
    by_contra e
    have p := path_count b (fun t u r => e (sites_mono (by omega) r))
    exact p.not_ge ((card_le_card (filter_subset_filter _ x)).trans (h j b))
  rw [← show sites V M i a = _ from b.symm]
  exact b

end Frankl.FiniteThreshold
