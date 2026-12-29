module

public import Frankl.TripleBranches

/-!
# Counting upper closures of the prescribed rows on each column
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def coverAt (V : Finset α) (P : CubeFamily α) (i : α) :=
  V.powerset.filter (fun Y => ∃ X ∈ P, i ∈ X ∧ X ⊆ Y)

lemma mem_coverAt : Y ∈ coverAt V P i ↔
    Y ⊆ V ∧ ∃ X ∈ P, i ∈ X ∧ X ⊆ Y := by
  simp only [coverAt,mem_filter,mem_powerset]

lemma coverAt_fit (V : Finset α) (P : CubeFamily α) (i : α) : coverAt V P i ⊆ V.powerset :=
  filter_subset ..

lemma coverAt_here (y : Y ∈ coverAt V P i) : i ∈ Y := by
  obtain ⟨_,_,_,u,v⟩ := mem_coverAt.mp y
  exact v u

lemma coverAt_col (V : Finset α) (P : CubeFamily α) (i : α) :
    col (coverAt V P i) i = coverAt V P i :=
  filter_eq_self.mpr (fun _ x => coverAt_here x)

lemma coverAt_sub (p : P ⊆ V.powerset) (i : α) : col P i ⊆ coverAt V P i := by
  intro X x
  obtain ⟨y,z⟩ := mem_filter.mp x
  exact mem_coverAt.mpr ⟨mem_powerset.mp (p y),X,y,z,Subset.rfl⟩

lemma coverAt_cut (a : A ⊆ avoid V P ∅ i) : A ⊆ avoid V (coverAt V P i) ∅ i := by
  intro Y y
  obtain ⟨v,w⟩ := mem_filter.mp (a y)
  refine mem_filter.mpr ⟨v,?_⟩
  rintro ⟨Z,z,_,d⟩
  rw [union_empty] at z
  obtain ⟨_,X,x,u,t⟩ := mem_coverAt.mp z
  exact w ⟨X,mem_union_left _ x,u,d.mono_right t⟩

lemma lift_bound (a : A ⊆ avoid V P ∅ i) :
    (#(coverAt V P i):ℝ) ≤ (2:ℝ)^#(V.erase i) - #A := by
  simpa only [coverAt_col] using col_room (coverAt_fit ..) (coverAt_cut a)

lemma upper_missing (y : Y ∈ coverAt V P i) (n : Y ∉ coverAt V P j) :
    Y.erase j ∈ cross V (coverAt V P i) i j := by
  obtain ⟨v,X,x,u,t⟩ := mem_coverAt.mp y
  have h : j ∉ X := fun z => n (mem_coverAt.mpr ⟨v,X,x,z,t⟩)
  have m : X ⊆ Y.erase j := fun _ r => mem_erase.mpr ⟨fun e => h (e ▸ r),t r⟩
  have w := mem_coverAt.mpr ⟨(erase_subset _ _).trans v,X,x,u,m⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨w,m u⟩,mem_powerset.mpr (erase_subset_erase j v)⟩

theorem lifted_pair (V : Finset α) (P : CubeFamily α) (i j : α) :
    #(coverAt V P i) ≤ #(coverAt V P j) + 2*#(cross V (coverAt V P i) i j) := by
  let D := cross V (coverAt V P i) i j
  have v : coverAt V P i ⊆ coverAt V P j ∪ (D ∪ D.image (insert j)) := by
    intro Y y
    by_cases x : Y ∈ coverAt V P j
    · exact mem_union_left _ x
    have z := upper_missing y x
    refine mem_union_right _ ?_
    by_cases a : j ∈ Y
    · exact mem_union_right _ (mem_image.mpr ⟨_,z,insert_erase a⟩)
    rw [erase_eq_of_notMem a] at z
    exact mem_union_left _ z
  have w := (card_le_card v).trans (card_union_le ..)
  have t := card_union_le D (D.image (insert j))
  have e : #(D.image (insert j)) ≤ #D := card_image_le
  change _ ≤ #(coverAt V P j)+2*#D
  omega


end Frankl.TripleFC
