module

public import Frankl.FourthLift

/-!
# Two disjoint counts in the upper face of each other closure
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D R : CubeFamily α} {F G : α → CubeFamily α}

lemma Half.occurrences (p : P ⊆ V.powerset) (hi : i ∈ V) (v : Half V P i A C) (j : α) :
    #(col A j) + #(col C j) ≤ #(col P j) := by
  rw [halves (P:=col P j) ((filter_subset ..).trans p) hi]
  apply Nat.add_le_add
  · apply card_le_card
    intro X x
    obtain ⟨s,t⟩ := mem_filter.mp x
    obtain ⟨a,b⟩ := mem_face₀.mp (v.low s)
    exact mem_face₀.mpr ⟨a,mem_filter.mpr ⟨b,t⟩⟩
  apply card_le_card
  intro X x
  obtain ⟨s,t⟩ := mem_filter.mp x
  obtain ⟨a,b⟩ := mem_face₁.mp (v.up s)
  exact mem_face₁.mpr ⟨a,mem_filter.mpr ⟨b,mem_insert_of_mem t⟩⟩

lemma Half.include_low (v : Half V P i A C) (j : α) :
    coverAt (V.erase i) A j ⊆ face₀ (V.erase i) (coverAt V P j) := by
  intro X x
  obtain ⟨s,Y,y,t,b⟩ := mem_coverAt.mp x
  exact mem_face₀.mpr ⟨s,mem_coverAt.mpr
    ⟨s.trans (erase_subset ..),Y,(mem_face₀.mp (v.low y)).2,t,b⟩⟩

lemma Half.extra (hi : i ∈ V) (v : Half V P i A C) (j : α) (D : CubeFamily α) :
    #(coverAt (V.erase i) A j \ D) + #(other V P i D j) ≤
      #(face₁ i (V.erase i) (coverAt V P j)) := by
  have w : Disjoint (coverAt (V.erase i) A j \ D) (other V P i D j) :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_inter.mp y).2
  rw [← card_union_of_disjoint w]
  refine card_le_card (union_subset ?_ inter_subset_left)
  intro X x
  obtain ⟨a,b⟩ := mem_face₀.mp (v.include_low j (mem_sdiff.mp x).1)
  exact mem_face₁.mpr ⟨a,rising_cover V P j X b i hi⟩

lemma Half.closures (hi : i ∈ V) (v : Half V P i A C) (j : α) (D : CubeFamily α) :
    #(coverAt (V.erase i) A j) + #(coverAt (V.erase i) A j \ D) +
      #(other V P i D j) ≤ #(coverAt V P j) := by
  rw [halves (coverAt_fit ..) hi,add_assoc]
  exact Nat.add_le_add (card_le_card (v.include_low j)) (v.extra hi j D)

lemma Half.charge (p : P ⊆ V.powerset) (hi : i ∈ V) (v : Half V P i A C) (j : α)
    (ne : price V P j ≠ 1) (D : CubeFamily α) :
    (#(col A j):ℝ)+#(col C j)+#(coverAt (V.erase i) A j)+
      #(coverAt (V.erase i) A j \ D)+#(other V P i D j) ≤ price V P j*2^#(V.erase i) := by
  have a := Nat.cast_le (α:=ℝ) |>.mpr (v.occurrences p hi j)
  have b := Nat.cast_le (α:=ℝ) |>.mpr (v.closures hi j D)
  push_cast at a b
  have z : price V P j = fraction V P j + upperPart V P j :=
    (min_choice _ _).resolve_left ne
  rw [z,fraction,upperPart,size_erase hi,← add_div,div_mul_cancel₀ _ (by positivity)]
  linarith only [a,b]

lemma Half.own (p : P ⊆ V.powerset) (hi : i ∈ V) (v : Half V P i A C) :
    price V P i ≤ level (V.erase i) C + level (V.erase i) (lifted V P i) := by
  rcases v.either with a|a
  · rw [price,fraction,upperPart,size_erase hi,level,level,a,lifted_count hi]
    exact min_le_right ..
  have b := level_mono (V.erase i) (v.lift p)
  have u : level (V.erase i) C = 1/2 := by
    rw [level,a]
    have m : (0:ℝ) < 2^#(V.erase i) := by positivity
    field_simp
  exact (min_le_left ..).trans (by linarith only [u,b])


end Frankl.QuarterFC
