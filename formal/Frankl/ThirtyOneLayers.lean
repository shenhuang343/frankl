module

public import Frankl.ThirtyOneShape

/-!
# Charging the two singleton patterns only once
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}

lemma singleton_bound (p : Envelope S A F) (D : CubeFamily α) :
    strata S F 1 ≤ (∑ i ∈ S, #(F i \ D)) + #(rows S D 1) := by
  have z := col_rows S D 1
  rw [one_mul] at z
  rw [← z,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have a : rows S (F i) 1 ⊆ (F i \ D) ∪ col (rows S D 1) i := by
    intro X x
    obtain ⟨q,y⟩ := mem_filter.mp x
    by_cases b : X ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨b,y⟩, p.atCol i hi X q⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨q,b⟩)
  exact (card_le_card a).trans (card_union_le ..)

lemma two_cost (p : Envelope S A F) (u : #S = 2) (D : CubeFamily α) :
    130*#A ≤ 130*#(rows S A 0)+21*(∑ i ∈ S, #(col A i))+
      51*((∑ i ∈ S, #(F i))+(∑ i ∈ S, #(F i \ D))+#(rows S D 1)) := by
  have a := rows_total S A
  have v := strata_dom p 1
  have w := strata_dom p 2
  have y := strata_inc p 1
  have q := singleton_bound p D
  rw [total_col,strata_total]
  rw [u] at a y ⊢
  norm_num [sum_range_succ] at a v w y ⊢
  omega

lemma singles_at_two (D : CubeFamily α) (ne : j ≠ i) :
    2*(#(rows {j,i} D 1):ℝ) ≤ 2*#D - mark j D - mark i D := by
  have a := rows_total {j,i} D
  have b := total_col {j,i} D
  have c := col_withoutCol D i
  have d := col_withoutCol D j
  norm_num [sum_range_succ,ne] at a b
  have r : (#(rows {j,i} D 1):ℝ) ≤ #(withoutCol D j) + (#(withoutCol D i):ℝ) := by
    norm_cast
    omega
  rw [mark_without,mark_without] at r
  linarith only [r]



/-- Lower face contribution before normalizing by the size of the cube. -/
noncomputable def tilted (A : CubeFamily α) (F : α → CubeFamily α)
    (D : CubeFamily α) (i : α) : ℝ :=
  #A - (7*(#(col A i):ℝ)+17*((#(F i):ℝ)+#(F i \ D)))/12

lemma tilted_le (p : Envelope V A F) (hi : i ∈ V) (D : CubeFamily α) :
    tilted A F D i ≤ QuarterFC.loss A F i := by
  have r : (#(col A i):ℝ) ≤ #(F i) := by exact_mod_cast card_le_card (p.sub i hi)
  unfold tilted QuarterFC.loss
  linarith only [r,Nat.cast_nonneg (α:=ℝ) #(F i \ D)]

theorem pair_tilted (p : Lower V A F) (hj : j ∈ V) (hi : i ∈ V.erase j)
    (D : CubeFamily α) :
    tilted A F D j/2^#V + tilted A F D i/2^#V ≤
      -29*QuarterFC.level V A/18 + 65/288 + 17*(QuarterFC.level V D-(QuarterFC.direction V D j+QuarterFC.direction V D i)/2)/12 := by
  have ne := (mem_erase.mp hi).1.symm
  have a : ({j,i} : Finset α) ⊆ V :=
    insert_subset_iff.mpr ⟨hj,singleton_subset_iff.mpr (mem_of_mem_erase hi)⟩
  have u : #({j,i} : Finset α) = 2 := by simp [ne]
  have s := p.sparse _ a (by omega) (by omega)
  have b := (Nat.cast_le (α:=ℝ)).mpr (two_cost (p.restrict a) u D)
  rw [u] at s
  simp only [sum_pair ne] at b
  push_cast at b
  unfold tilted QuarterFC.level QuarterFC.direction
  field_simp
  linarith only [s,b,singles_at_two D ne]


end Frankl.NearQuarter
