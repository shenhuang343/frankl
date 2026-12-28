module

public import Frankl.ShortestPetal

/-!
# Comparing all prices with the shortest chosen set
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q y c : α → ℝ} {r s : ℕ} {a b t : α}

lemma Core.to_center (f : Core y X Y j) (x : i ∈ Y) (n : W ⊆ X.erase i)
    (k : #Y ≤ #W) :
    ∃ t ∈ W, y j ≤ y t ∧ insert i (W.erase t) ⊆ X.erase j := by
  obtain ⟨h,o⟩ := subset_erase.mp n
  have ij : i ≠ j := fun e => f.outside (e ▸ x)
  have u : i ∈ X.erase j := mem_erase.mpr ⟨ij,f.inside x⟩
  by_cases d : j ∈ W
  · exact ⟨j,d,le_rfl,insert_subset u (erase_subset_erase _ h)⟩
  have m : ¬ W ⊆ Y := by
    intro a
    exact o (eq_of_subset_of_card_le a k ▸ x)
  obtain ⟨t,v,l⟩ := not_subset.mp m
  exact ⟨t,v,f.large t (h v) l,
    insert_subset u ((erase_subset ..).trans (subset_erase.mpr ⟨h,d⟩))⟩

lemma Core.charge (f : Core y X Y j) (x : i ∈ Y) (n : W ⊆ X.erase i)
    (k : #Y ≤ #W) :
    den #W * rate y (X.erase j) + (y j-y i) ≤ ∑ t ∈ W, y t := by
  obtain ⟨t,u,a,b⟩ := f.to_center x n k
  obtain ⟨h,l⟩ := exchange u (subset_erase.mp n).2 y
  have g := offer _ b ⟨_,mem_insert_self ..⟩ y
  rw [h,l] at g
  linarith only [g,a]

lemma Core.offset (f : Core y X Y j) (x : i ∈ Y) (h : #X = r+1) (sr : 2 ≤ #X) :
    den r * rate y (X.erase j) + (y j-y i) ≤ den r * rate y (X.erase i) := by
  have p := skip_one sr (f.inside x)
  have v := optimal y p
  have q := f.charge x v.1 (f.least i (f.inside x))
  rw [← value y v.2.1,← rate] at q
  have m := den_pos (card_pos.mpr v.2.1)
  have g : rate y (X.erase j) ≤ rate y (X.erase i) := by
    apply le_of_mul_le_mul_left _ m
    linarith only [q,f.small i x]
  have a := card_le_card v.1
  rw [card_erase_of_mem (f.inside x),h,Nat.add_sub_cancel] at a
  linarith only [q,mul_le_mul_of_nonneg_right (den_mono a) (sub_nonneg.mpr g)]

lemma Core.at_least_two (f : Core y X Y j) (b : ∀ i ∈ X, rate y (X.erase i) < y i)
    (sr : 2 ≤ #X) : 2 ≤ #Y := by
  by_contra! e
  have z := card_pos.mpr f.nonempty
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show #Y = 1 by omega)
  have u := mem_singleton_self i
  have h := f.offset (r:=#X-1) u (by omega) sr
  have w : rate y (X.erase j) = y i := by rw [f.cost];norm_num [FactorCosts.price]
  rw [w] at h
  have p := mul_lt_mul_of_pos_left (b i (f.inside u)) (den_pos (show 0 < #X-1 by omega))
  linarith only [f.small i u,p,h]


end Frankl.DegreeBound
