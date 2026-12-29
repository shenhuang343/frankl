module

public import Frankl.PentagonMirror

/-!
# Pair and coatom counts in an upset with no common mark
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α}

def rankRows (D : CubeFamily α) (k : ℕ) := D.filter fun X => #X = k

structure Spread (V : Finset α) (D : CubeFamily α) : Prop extends CutFive V D where
  small : #D ≤ 16
  apart : ∀ i ∈ V, mark i D ≠ #D

lemma Spread.top (v : Spread V D) : V ∈ D := by
  obtain ⟨X,x⟩ := card_pos.mp (show 0 < #D by have := v.low;omega)
  exact upward v.up x (mem_powerset.mp (v.fit x)) Subset.rfl

lemma Spread.coatom (v : Spread V D) (i) (hi : i ∈ V) : V.erase i ∈ D := by
  have y := mt (common_iff D i).mpr (v.apart i hi)
  push Not at y
  obtain ⟨X,x,a⟩ := y
  exact upward v.up x (subset_erase.mpr ⟨mem_powerset.mp (v.fit x),a⟩) (erase_subset ..)

lemma Spread.minSize (v : Spread V D) (x : X ∈ D) : 2 ≤ #X := by
  by_contra! b
  obtain ⟨i,hi,u⟩ : ∃ i ∈ V, X ⊆ {i} := by
    rcases (show #X=0 ∨ #X=1 by omega) with t|t
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #V by rw [v.size];decide)
      rw [card_eq_zero.mp t]
      exact ⟨i,hi,empty_subset _⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp t
    exact ⟨i,mem_powerset.mp (v.fit x) (mem_singleton_self _),Subset.rfl⟩
  have a : col V.powerset i ⊆ D := by
    intro Y y
    obtain ⟨s,t⟩ := mem_filter.mp y
    exact upward v.up x (u.trans (singleton_subset_iff.mpr t)) (mem_powerset.mp s)
  have k := full_col hi
  rw [v.size] at k
  norm_num at k
  have t : #(col V.powerset i) = 16 := by exact_mod_cast k
  have e := eq_of_subset_of_card_le a (v.small.trans_eq t.symm)
  have y := v.coatom i hi
  rw [← e] at y
  exact notMem_erase i V (mem_filter.mp y).2

lemma Spread.coatoms (v : Spread V D) : 5 ≤ #(rankRows D 4) := by
  have a : V.image (fun i => V.erase i) ⊆ rankRows D 4 := by
    intro X x
    obtain ⟨i,hi,rfl⟩ := mem_image.mp x
    exact mem_filter.mpr ⟨v.coatom _ hi,by rw [card_erase_of_mem hi,v.size]⟩
  have t := card_le_card a
  rwa [card_image_of_injOn (erase_injective Subset.rfl),v.size] at t

lemma Spread.levels (v : Spread V D) :
    #(rankRows D 2) + #(rankRows D 3) + 6 ≤ #D := by
  have f : rankRows D 2 ∪ rankRows D 3 ⊆ D := union_subset (filter_subset ..) (filter_subset ..)
  have t := card_le_card (insert_subset_iff.mpr
    ⟨v.top,union_subset f (show rankRows D 4 ⊆ D from filter_subset ..)⟩)
  have a : V ∉ rankRows D 2 ∪ rankRows D 3 ∪ rankRows D 4 := by
    simp [rankRows,v.size]
  have b : Disjoint (rankRows D 2 ∪ rankRows D 3) (rankRows D 4) := by
    refine disjoint_left.mpr fun X x y => ?_
    have := (mem_filter.mp y).2
    rcases mem_union.mp x with u|u <;> have := (mem_filter.mp u).2 <;> omega
  have c : Disjoint (rankRows D 2) (rankRows D 3) :=
    disjoint_left.mpr fun _ x y => by
      have := (mem_filter.mp x).2
      have := (mem_filter.mp y).2
      omega
  rw [card_insert_of_notMem a,card_union_of_disjoint b,card_union_of_disjoint c] at t
  have := v.coatoms
  omega


theorem Spread.boundary (v : Spread V D) :
    (#D:ℝ)+14-2*#(rankRows D 2) ≤ total V D := by
  have a (X) (x : X ∈ D) :
      1 - 2*(if #X=2 then (1:ℝ) else 0) + 2*(if #X=4 then 1 else 0)
        + 4*(if X=V then 1 else 0) ≤ 2*(#X:ℝ)-#V := by
    by_cases m : X=V
    · rw [m,v.size]
      norm_num
    have l := v.minSize x
    have u : #X ≤ 4 := by
      by_contra! y
      exact m (eq_of_subset_of_card_le (mem_powerset.mp (v.fit x)) (by rw [v.size];omega))
    rw [ite_eq_right m,v.size]
    rcases (show #X=2 ∨ #X=3 ∨ #X=4 by omega) with e|e|e <;> rw [e] <;> norm_num
  have e : D.filter (·=V) = {V} := by
    ext Z
    simp only [mem_filter,mem_singleton]
    exact ⟨And.right,fun a => ⟨a.symm ▸ v.top,a⟩⟩
  have t := sum_le_sum a
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one,e,card_singleton,Nat.cast_one] at t
  have u : (5:ℝ) ≤ #(rankRows D 4) := by exact_mod_cast v.coatoms
  rw [total_rows v.fit,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold rankRows at u ⊢
  linarith only [t,u]

end Frankl.EndpointFC
