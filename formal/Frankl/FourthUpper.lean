module

public import Frankl.FourthExcess

/-!
# Individual and pair estimates for the upper section
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {G : α → CubeFamily α} {D R : CubeFamily α}

lemma Upper.room (p : Upper V A R D G) (hi : i ∈ V) :
    #R ≤ #(G i) + 2*#(withoutCol D i) := by
  let B := withoutCol D i
  have r : R ⊆ G i ∪ (B ∪ B.image (insert i)) := by
    intro X x
    by_cases t : X ∈ G i
    · exact mem_union_left _ t
    apply mem_union_right
    by_cases u : i ∈ X
    · exact mem_union_right _ (mem_image.mpr ⟨X.erase i,mem_filter.mpr
        ⟨p.up (p.erase i hi X x t),notMem_erase _ _⟩,insert_erase u⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨p.up x,u⟩)
  rw [two_mul]
  exact (card_le_card r).trans ((card_union_le ..).trans
    (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _))

lemma mark_without (D : CubeFamily α) (i : α) :
    (#(withoutCol D i):ℝ) = ((#D:ℝ) - mark i D)/2 := by
  rw [mark_split]
  have v : (#(col D i):ℝ) + #(withoutCol D i) = #D := by exact_mod_cast col_withoutCol D i
  linarith only [v]

lemma Upper.single (p : Upper V A R D G) (hi : i ∈ V) :
    excess D A G i ≤ (#D:ℝ)-#R + #(withoutCol A i) := by
  have q := Nat.cast_le (α:=ℝ) |>.mpr (p.room hi)
  push_cast at q
  rw [mark_without] at q
  unfold excess
  linarith only [q]

lemma Upper.below (p : Upper V A R D G) (hi : i ∈ V) :
    -((#(withoutCol D i)):ℝ) ≤ excess D A G i := by
  have q : (#(G i):ℝ) ≤ #(col D i) := by
    norm_cast
    exact card_le_card fun X x => mem_filter.mpr ⟨p.fit i hi x,p.atCol i hi X x⟩
  rw [excess,mark_split]
  linarith only [q,Nat.cast_nonneg (α:=ℝ) #(withoutCol A i)]

lemma Upper.duplicate (p : Upper V A R D G) (hi : i ∈ V) (hj : j ∈ V) :
    2*#(withoutCol A j) ≤ 2*#(withoutCol (withoutCol D j) i) + #(G i) := by
  have d : col (withoutCol A j) i ⊆ withoutCol (G i) j := by
    intro X x
    obtain ⟨a,b⟩ := mem_filter.mp x
    obtain ⟨t,y⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨p.sub i hi (mem_filter.mpr ⟨t,b⟩),y⟩
  have a : withoutCol (withoutCol A j) i ⊆ withoutCol (withoutCol D j) i :=
    filter_subset_filter _ (filter_subset_filter _ (p.inside.trans p.up))
  have := card_le_card a
  have := card_le_card d
  have := twice_without (p.inc i hi) hj
  have := col_withoutCol (withoutCol A j) i
  omega



lemma full_col (hi : i ∈ V) : (#(col V.powerset i):ℝ) = (2:ℝ)^#V/2 := by
  have a := cube_mark hi
  rw [mark_eq,card_powerset] at a
  push_cast at a
  unfold col
  linarith only [a]

lemma full_both (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :
    (#(col (col V.powerset i) j):ℝ) = (2:ℝ)^#V/4 := by
  have v := high_face hi (fun X => if j ∈ X then (1:ℝ) else 0)
  simp only [mem_insert,ne.symm,false_or,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at v
  have t := full_col hj
  unfold col at t ⊢
  linarith only [v,t]

lemma without_swap (A : CubeFamily α) (i j : α) :
    withoutCol (withoutCol A i) j = withoutCol (withoutCol A j) i := by
  ext
  simp only [withoutCol,mem_filter,and_right_comm]

lemma two_marks (d : D ⊆ V.powerset) (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :
    mark i D + mark j D + 2 * #(withoutCol (withoutCol D i) j) ≤ (2:ℝ)^#V/2 := by
  have r : (#(col (col D i) j):ℝ) ≤ #(col (col V.powerset i) j) := by
    norm_cast
    exact card_le_card (filter_subset_filter _ (filter_subset_filter _ d))
  rw [full_both hi hj ne] at r
  have t : #(col D i) + #(col D j) + #(withoutCol (withoutCol D i) j) =
      #D + #(col (col D i) j) := by
    have a : #(col D j) = #(col (col D i) j) + #(col (withoutCol D i) j) := by
      have q := col_withoutCol (col D j) i
      simpa only [col,withoutCol,filter_filter,and_comm] using q.symm
    have := col_withoutCol D i
    have := col_withoutCol (withoutCol D i) j
    omega
  have b := congrArg (Nat.cast (R:=ℝ)) t
  push_cast at b
  rw [mark_eq,mark_eq]
  unfold col at b r
  linarith only [b,r]

theorem Upper.pair (p : Upper V A R D G) (d : D ⊆ V.powerset) (hi : i ∈ V)
    (hj : j ∈ V) (ne : i ≠ j) :
    2*excess D A G i + excess D A G j ≤
      3*(2:ℝ)^#V/4 - mark i D - mark j D/2 + 3*((#D:ℝ)-#R)/2 := by
  have b := Nat.cast_le (α:=ℝ) |>.mpr (p.duplicate hi hj)
  have c := Nat.cast_le (α:=ℝ) |>.mpr (p.duplicate hj hi)
  rw [without_swap] at b
  push_cast at b c
  have a := p.single hi
  unfold excess at a ⊢
  linarith only [b,c,a,two_marks d hi hj ne]


end Frankl.QuarterFC
