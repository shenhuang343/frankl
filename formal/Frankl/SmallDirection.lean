module

public import Frankl.FourthFree

/-!
# The boundary of a four-dimensional upset without a common mark
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α}

structure Four (V : Finset α) (D : CubeFamily α) : Prop where
  size : #V = 4
  fit : D ⊆ V.powerset
  up : Rising V D
  low : 4 ≤ #D

lemma total_rows (a : D ⊆ V.powerset) :
    total V D = ∑ X ∈ D, (2*(#X:ℝ) - #V) := by
  rw [FinerFC.total]
  simp only [mark]
  rw [sum_comm]
  refine sum_congr rfl fun X x => ?_
  have t : V.filter (· ∈ X) = X := filter_mem_eq_inter.trans
    (inter_eq_right.mpr (mem_powerset.mp (a x)))
  calc
    _ = ∑ i ∈ V, (2*(if i ∈ X then (1:ℝ) else 0)-1) := by
      apply sum_congr rfl
      intro i _
      by_cases b : i ∈ X <;> norm_num [b]
    _ = _ := by rw [sum_sub_distrib,← mul_sum,← sum_filter,t];simp

lemma common_iff (D : CubeFamily α) (i : α) :
    mark i D = #D ↔ ∀ X ∈ D, i ∈ X := by
  rw [mark_eq]
  have t : D.filter (i ∈ ·) ⊆ D := filter_subset ..
  constructor
  · intro h
    have a : #(D.filter (i ∈ ·)) = #D := by
      exact_mod_cast (show (#(D.filter (i ∈ ·)):ℝ) = #D by linarith only [h])
    have b := eq_of_subset_of_card_le t a.ge
    exact fun X x => (mem_filter.mp (show X ∈ D.filter (i ∈ ·) by rwa [b])).2
  · intro h
    rw [filter_true_of_mem h]
    ring

lemma erase_injective (w : W ⊆ V) : Set.InjOn (fun i => V.erase i) ↑W := by
  intro i hi j _ e
  by_contra h
  change V.erase i = V.erase j at e
  exact notMem_erase i V (e.symm ▸ (mem_erase.mpr ⟨h,w hi⟩ : i ∈ V.erase j))

lemma small_row (v : Four V D) (h : #D ≤ 8) (x : X ∈ D) (s : #X ≤ 1) :
    #D = 8 ∧ ∃ i ∈ V, mark i D = #D := by
  obtain ⟨i,hi,u⟩ : ∃ i ∈ V, X ⊆ {i} := by
    rcases s.eq_or_lt with t|t
    · obtain ⟨i,rfl⟩ := card_eq_one.mp t
      exact ⟨i,mem_powerset.mp (v.fit x) (mem_singleton_self _),Subset.rfl⟩
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #V by rw [v.size];decide)
    rw [card_eq_zero.mp (by omega : #X=0)]
    exact ⟨i,hi,empty_subset _⟩
  have a : col V.powerset i ⊆ D := by
    intro Y y
    obtain ⟨b,c⟩ := mem_filter.mp y
    exact upward v.up x (u.trans (singleton_subset_iff.mpr c)) (mem_powerset.mp b)
  have b := full_col hi
  rw [v.size] at b
  norm_num at b
  have t : #(col V.powerset i) = 8 := by exact_mod_cast b
  have e : col V.powerset i = D := eq_of_subset_of_card_le a (by omega)
  rw [e] at t
  refine ⟨t,i,hi,(common_iff ..).mpr fun Y y => ?_⟩
  rw [← e] at y
  exact (mem_filter.mp y).2


lemma coatom_floor (v : Four V D) (m : ∀ X ∈ D, 2 ≤ #X)
    (w : W ⊆ V) (u : ∀ i ∈ W, mark i D ≠ #D) :
    4 + 2*(#W:ℝ) ≤ total V D := by
  let C := W.image (fun j => V.erase j)
  have t (i) (hi : i ∈ W) : V.erase i ∈ D := by
    have s := mt (common_iff D i).mpr (u i hi)
    push Not at s
    obtain ⟨X,x,r⟩ := s
    exact upward v.up x (subset_erase.mpr ⟨mem_powerset.mp (v.fit x),r⟩) (erase_subset ..)
  have c : C ⊆ D := by
    intro X x
    obtain ⟨i,hi,rfl⟩ := mem_image.mp x
    exact t i hi
  have size (X) (x : X ∈ C) : #X = 3 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp x
    rw [card_erase_of_mem (w hi),v.size]
  have k : V ∉ C := fun y => by have := size V y;rw [v.size] at this;omega
  obtain ⟨X,x⟩ := card_pos.mp (show 0 < #D by have := v.low;omega)
  have a : V ∈ D := upward v.up x (mem_powerset.mp (v.fit x)) Subset.rfl
  rw [total_rows v.fit,v.size]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (insert_subset_iff.mpr ⟨a,c⟩) (fun Y y _ => ?_))
  · rw [sum_insert k,v.size,sum_congr (rfl : C = C) (fun Y y =>
      show 2*(#Y:ℝ) - (↑(4:ℕ):ℝ) = 2 by rw [size _ y];norm_num),sum_const,nsmul_eq_mul,
      show #C = #W from card_image_of_injOn (erase_injective w)]
    norm_num
    linarith
  have q : (2:ℝ) ≤ #Y := by exact_mod_cast m Y y
  norm_num
  linarith only [q]

theorem Four.peak (v : Four V D) (h : #D ≤ 8) (s : total V D < 12) :
    ∃ i ∈ V, mark i D = #D := by
  by_contra! f
  have m (X) (x : X ∈ D) : 2 ≤ #X := by
    by_contra! u
    obtain ⟨_,i,hi,e⟩ := small_row v h x (by omega)
    exact f i hi e
  have t := coatom_floor v m Subset.rfl f
  rw [v.size] at t
  norm_num at t
  exact s.not_ge t

theorem Four.pair (v : Four V D) (h : #D = 4) (s : total V D < 10) :
    ∃ i ∈ V, ∃ j ∈ V, i ≠ j ∧ mark i D = #D ∧ mark j D = #D := by
  obtain ⟨i,hi,e⟩ := v.peak (by omega) (by linarith only [s])
  refine ⟨i,hi,?_⟩
  by_contra! b
  have m (X) (x : X ∈ D) : 2 ≤ #X := by
    by_contra! u
    have := (small_row v (by omega) x (by omega)).1
    omega
  have t := coatom_floor v m (erase_subset i V)
    (fun j hj => b j (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm e)
  rw [card_erase_of_mem hi,v.size] at t
  norm_num at t
  exact s.not_ge t

end Frankl.EndpointFC
