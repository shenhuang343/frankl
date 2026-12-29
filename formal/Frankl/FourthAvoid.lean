module

public import Frankl.FourthHalf

/-!
# Recounting the lowest layer by deleting marked columns
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma rising_cover (V : Finset α) (P : CubeFamily α) (i : α) :
    Rising V (coverAt V P i) := by
  intro X x j hj
  obtain ⟨s,Y,y,u,t⟩ := mem_coverAt.mp x
  exact mem_coverAt.mpr ⟨insert_subset_iff.mpr ⟨hj,s⟩,Y,y,u,t.trans (subset_insert ..)⟩

lemma rows_sub (w : A ⊆ face₀ V P) (S : Finset α) :
    rows S A 0 ⊆ P ∩ (V \ S).powerset := by
  intro X x
  obtain ⟨y,t⟩ := mem_filter.mp x
  obtain ⟨a,b⟩ := mem_face₀.mp (w y)
  refine mem_inter.mpr ⟨b,mem_powerset.mpr ?_⟩
  intro i hi
  exact mem_sdiff.mpr ⟨a hi,fun h =>
    (notMem_empty _ (card_eq_zero.mp t ▸ (mem_inter.mpr ⟨h,hi⟩ : i ∈ S ∩ X)))⟩

lemma Dense.rows_zero (p : Dense V P) (hi : i ∈ V) (w : A ⊆ face₀ (V.erase i) P)
    (v : S ⊆ V.erase i) (u : #S ≤ 4) :
    (2:ℝ)^#S * #(rows S A 0) ≤ (2:ℝ)^#(V.erase i)/4 := by
  have n := p.size
  have t := card_erase_add_one hi
  have m : #(V.erase i \ S) + #S = #(V.erase i) := by
    rw [card_sdiff_of_subset v,Nat.sub_add_cancel (card_le_card v)]
  have z := p.rest (V.erase i \ S) (sdiff_subset.trans (erase_subset ..)) (by omega) (by omega)
  have a := card_le_card (rows_sub w S)
  have b : (4:ℝ)*#(rows S A 0) ≤ 2^#(V.erase i \ S) := by
    exact_mod_cast (show 4*#(rows S A 0) ≤ 2^#(V.erase i \ S) by omega)
  rw [← m,pow_add]
  linarith only [mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 2^#S by positivity)]

lemma Half.lower (p : Dense V P) (hi : i ∈ V) (v : Half V P i A C) :
    Lower (V.erase i) A (coverAt (V.erase i) A) := by
  have a : A ⊆ (V.erase i).powerset := v.low.trans (filter_subset ..)
  exact ⟨⟨fun _ _ => rising_cover _ _ _,fun _ _ _ z => coverAt_here z,
    fun _ _ => coverAt_sub a _⟩,fun _ _ => coverAt_fit ..,fun _ w _ u => p.rows_zero hi v.low w u⟩

lemma rising_model (a : A ⊆ V.powerset) (r : Rising V A) : Rising V (model V A) := by
  intro X x i hi
  obtain ⟨v,t⟩ := (mem_model a).mp x
  exact (mem_model a).mpr ⟨insert_subset_iff.mpr ⟨hi,v⟩,fun y =>
    t (upward r y (sdiff_subset_sdiff Subset.rfl (subset_insert ..)) sdiff_subset)⟩

lemma level_model (a : A ⊆ V.powerset) :
    1 - level V (model V A) = level V A := by
  have m : (0:ℝ) < 2^#V := by positivity
  have t : #(dual V A) = #A := card_image_of_injOn (dual_inj a)
  rw [level,model,cast_sdiff (dual_cube V A),card_powerset,t,level]
  push_cast
  field_simp
  ring


end Frankl.QuarterFC
