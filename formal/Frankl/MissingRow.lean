module

public import Frankl.LocalWeights

/-!
# Missing rows and payments from small sets

The stability and missing-point arguments use actual finite set families.
Numerical payments and cover enumeration are checked separately.
-/
@[expose] public section
namespace Frankl.MissingRow
open Finset LocalWeights

variable {α : Type*} [DecidableEq α]
  {P H L U : Finset (Finset α)} {Y : Finset α} {j : α}

def uncovered (P : Finset (Finset α)) (Y : Finset α) (j : α) : Prop :=
  j ∈ Y ∧ ∀ X ∈ P, X ⊆ Y → j ∉ X

lemma largest (h : Stable P H) (hy : Y ∉ H) (ha : ∃ X ∈ H, X ⊆ Y) :
    ∃ j, uncovered P Y j ∧ uncovered H Y j := by
  let A := H.filter fun X => X ⊆ Y
  obtain ⟨X,hx,sx⟩ := ha
  obtain ⟨T, ht, full⟩ := exists_max_image A card ⟨X,mem_filter.mpr ⟨hx,sx⟩⟩
  obtain ⟨hT,sT⟩ := mem_filter.mp ht
  have ht' : ¬ Y ⊆ T := fun sub => hy (Subset.antisymm sub sT ▸ hT)
  obtain ⟨j,hj,out⟩ := not_subset.mp ht'
  have miss (B : Finset α) (sub : B ⊆ Y) (ok : T ∪ B ∈ H) : j ∉ B := by
    have inA : T ∪ B ∈ A := mem_filter.mpr ⟨ok, union_subset sT sub⟩
    have eq : T = T ∪ B := eq_of_subset_of_card_le subset_union_left (full _ inA)
    rw [eq] at out
    exact fun hin => out (mem_union_right _ hin)
  exact ⟨j, ⟨hj,fun B hB sub => miss B sub (h.2 T hT B hB)⟩,
    ⟨hj,fun B hB sub => miss B sub (h.1 T hT B hB)⟩⟩

lemma missing_point (h : Joined H) (hy : Y ∉ H) (ne : Y.Nonempty) :
    ∃ j, uncovered H Y j := by
  by_cases ha : ∃ X ∈ H, X ⊆ Y
  · obtain ⟨j,_,hj⟩ := largest (P := H) ⟨h,h⟩ hy ha
    exact ⟨j,hj⟩
  · obtain ⟨j,hj⟩ := ne
    exact ⟨j,hj,fun X hX sub => (ha ⟨X,hX,sub⟩).elim⟩

/-- A missing target either has no subrow in H or loses all subrows
containing some point that the pattern does not cover. -/
theorem payment (h : Stable P H) (hy : Y ∉ H)
    (g : Finset α → ℤ) (cost : ℤ) (pos : ∀ X ∈ L, 0 ≤ g X)
    (all : cost ≤ ∑ X ∈ L with X ⊆ Y, g X)
    (each : ∀ j, uncovered P Y j → cost ≤ ∑ X ∈ L with X ⊆ Y ∧ j ∈ X, g X) :
    cost ≤ ∑ X ∈ L \ H, g X := by
  by_cases ha : ∃ X ∈ H, X ⊆ Y
  · obtain ⟨j,hj,_,miss⟩ := largest h hy ha
    refine (each j hj).trans (sum_le_sum_of_subset_of_nonneg ?_
      fun X hx _ => pos X (mem_sdiff.mp hx).1)
    intro X hx
    obtain ⟨hX,sub,hit⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hX,fun hH => miss X hH sub hit⟩
  · refine all.trans (sum_le_sum_of_subset_of_nonneg ?_
      fun X hx _ => pos X (mem_sdiff.mp hx).1)
    intro X hx
    obtain ⟨hX,sub⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hX,fun hH => ha ⟨X,hH,sub⟩⟩

/-- Total payment on missing large sets is at most the savings on missing
small sets. Each column of the payment table has its own budget. -/
theorem budget (c : Finset α → ℤ) (g : Finset α → Finset α → ℤ)
    (pos : ∀ Y ∈ U, ∀ X ∈ L, 0 ≤ g Y X)
    (funded : ∀ X ∈ L, ∑ Y ∈ U, g Y X ≤ -c X)
    (due : ∀ Y ∈ U, Y ∉ H → c Y ≤ ∑ X ∈ L \ H, g Y X) :
    ∑ Y ∈ U \ H, c Y + ∑ X ∈ L \ H, c X ≤ 0 := by
  have a : ∑ Y ∈ U \ H, c Y ≤ ∑ Y ∈ U \ H, ∑ X ∈ L \ H, g Y X :=
    sum_le_sum fun Y hY => due Y (mem_sdiff.mp hY).1 (mem_sdiff.mp hY).2
  rw [sum_comm] at a
  have b : ∑ X ∈ L \ H, ∑ Y ∈ U \ H, g Y X ≤ ∑ X ∈ L \ H, -c X := by
    refine sum_le_sum fun X hX => ?_
    have hx := (mem_sdiff.mp hX).1
    exact (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun Y hY _ => pos Y hY X hx).trans (funded X hx)
  rw [sum_neg_distrib] at b
  omega

theorem empty_intersection (h : Stable P H)
    (c : Finset α → ℤ) (g : Finset α → Finset α → ℤ)
    (pos : ∀ Y ∈ U, ∀ X ∈ L, 0 ≤ g Y X)
    (funded : ∀ X ∈ L, ∑ Y ∈ U, g Y X ≤ -c X)
    (all : ∀ Y ∈ U, c Y ≤ ∑ X ∈ L with X ⊆ Y, g Y X)
    (each : ∀ Y ∈ U, ∀ j, uncovered P Y j →
      c Y ≤ ∑ X ∈ L with X ⊆ Y ∧ j ∈ X, g Y X)
    (split : (∑ X ∈ H, c X) + (∑ Y ∈ U \ H, c Y) + (∑ X ∈ L \ H, c X) = 0) :
    0 ≤ ∑ X ∈ H, c X := by
  have ok := budget (H := H) c g pos funded fun Y hY hy =>
    payment h hy (g Y) (c Y) (pos Y hY) (all Y hY) (each Y hY)
  omega

lemma other_point (h : Joined H) (hy : Y ∉ H) (i : α) (ne : (Y.erase i).Nonempty)
    (common : ∀ X ∈ H, i ∈ X) : ∃ j, j ≠ i ∧ uncovered H Y j := by
  by_cases ha : ∃ X ∈ H, X ⊆ Y
  · obtain ⟨j,hj⟩ := missing_point h hy
      (ne.mono (erase_subset i Y))
    obtain ⟨X,hx,sub⟩ := ha
    exact ⟨j,fun eq => hj.2 X hx sub (eq.symm ▸ common X hx), hj⟩
  · obtain ⟨j,hj⟩ := ne
    obtain ⟨neq,hj⟩ := mem_erase.mp hj
    exact ⟨j,neq,hj,fun X hx sub => (ha ⟨X,hx,sub⟩).elim⟩

/-- The baseline includes all possible negative terms and the forced
positive terms. Extra credit for Y can come from either presence or absence. -/
theorem common_point (h : Joined H) (i : α) (common : ∀ X ∈ H, i ∈ X)
    (c b : Finset α → ℤ) (g : Finset α → Finset α → ℤ) (base : ℤ)
    (ne : ∀ Y ∈ U, (Y.erase i).Nonempty)
    (pos : ∀ Y ∈ U, ∀ X ∈ L, 0 ≤ g Y X)
    (funded : ∀ X ∈ L, ∑ Y ∈ U, g Y X ≤ -c X)
    (yes : ∀ Y ∈ U, b Y ≤ c Y)
    (no : ∀ Y ∈ U, ∀ j ∈ Y, j ≠ i → b Y ≤ ∑ X ∈ L with X ⊆ Y ∧ j ∈ X, g Y X)
    (enough : 0 ≤ base + ∑ Y ∈ U, b Y)
    (split : base + (∑ Y ∈ U ∩ H, c Y) - (∑ X ∈ L \ H, c X) ≤ ∑ X ∈ H, c X) :
    0 ≤ ∑ X ∈ H, c X := by
  have due (Y) (hY : Y ∈ U) (hy : Y ∉ H) : b Y ≤ ∑ X ∈ L \ H, g Y X := by
    obtain ⟨j,neq,hj,miss⟩ := other_point h hy i (ne Y hY) common
    refine (no Y hY j hj neq).trans (sum_le_sum_of_subset_of_nonneg ?_
      fun X hx _ => pos Y hY X (mem_sdiff.mp hx).1)
    intro X hx
    obtain ⟨hX,sub,hit⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hX,fun hH => miss X hH sub hit⟩
  have a : ∑ Y ∈ U \ H, b Y ≤ ∑ Y ∈ U \ H, ∑ X ∈ L \ H, g Y X :=
    sum_le_sum fun Y hY => due Y (mem_sdiff.mp hY).1 (mem_sdiff.mp hY).2
  rw [sum_comm] at a
  have d : ∑ X ∈ L \ H, ∑ Y ∈ U \ H, g Y X ≤ ∑ X ∈ L \ H, -c X := by
    refine sum_le_sum fun X hX => ?_
    have hx := (mem_sdiff.mp hX).1
    exact (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun Y hY _ => pos Y hY X hx).trans (funded X hx)
  rw [sum_neg_distrib] at d
  have present : ∑ Y ∈ U ∩ H, b Y ≤ ∑ Y ∈ U ∩ H, c Y :=
    sum_le_sum fun Y hY => yes Y (mem_inter.mp hY).1
  have eq : (∑ Y ∈ U \ H, b Y) + (∑ Y ∈ U ∩ H, b Y) = ∑ Y ∈ U, b Y := by
    rw [← sdiff_inter_self_right U H, inter_comm H U, sum_sdiff inter_subset_left]
  omega

end Frankl.MissingRow
