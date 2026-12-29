module

public import Frankl.FourthRestriction

/-!
# Paying simultaneous excesses by disjoint rows
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {G : α → CubeFamily α} {D R : CubeFamily α}

/-- Upper section in one direction and the sections available in other directions. -/
structure Upper (V : Finset α) (A R D : CubeFamily α) (G : α → CubeFamily α)
    : Prop extends Envelope V A G where
  inside : A ⊆ R
  up : R ⊆ D
  fit : ∀ i ∈ V, G i ⊆ D
  erase : ∀ i ∈ V, ∀ X ∈ R, X ∉ G i → X.erase i ∈ R

def lone (A R : CubeFamily α) (G : α → CubeFamily α) (i : α) :=
  (col R i \ G i).filter (fun X => X.erase i ∈ A)

lemma Upper.lone_sub (p : Upper V A R D G) (hi : i ∈ V) :
    lone A R G i ⊆ R \ A := by
  intro X x
  obtain ⟨u,t⟩ := mem_sdiff.mp (mem_filter.mp x).1
  obtain ⟨v,w⟩ := mem_filter.mp u
  exact mem_sdiff.mpr ⟨v,fun h => t (p.sub _ hi (mem_filter.mpr ⟨h,w⟩))⟩

lemma Upper.lone_disjoint (p : Upper V A R D G) (hi : i ∈ V) (hj : j ∈ V)
    (ne : i ≠ j) : Disjoint (lone A R G i) (lone A R G j) := by
  refine disjoint_left.mpr fun X x y => ?_
  obtain ⟨a,t⟩ := mem_filter.mp x
  have b := (mem_filter.mp (mem_sdiff.mp a).1).2
  obtain ⟨c,d⟩ := mem_sdiff.mp (mem_filter.mp y).1
  have e := p.sub _ hj (mem_filter.mpr
    ⟨t,mem_erase.mpr ⟨ne.symm,(mem_filter.mp c).2⟩⟩)
  have u := p.inc _ hj _ e _ hi
  exact d (by rwa [insert_erase b] at u)

lemma Upper.lone_card (p : Upper V A R D G) (w : S ⊆ V) :
    ∑ i ∈ S, #(lone A R G i) ≤ #(R \ A) := by
  rw [← card_biUnion fun _ x _ y e => p.lone_disjoint (w x) (w y) e]
  exact card_le_card (biUnion_subset.mpr fun _ x => p.lone_sub (w x))

lemma Upper.recover (p : Upper V A R D G) (hi : i ∈ V) :
    #(col D i \ G i) ≤ #(D \ R) + #(lone A R G i) + #(withoutCol (D \ A) i) := by
  let B := withoutCol (D \ A) i
  have q : col D i \ G i ⊆ (D \ R) ∪ lone A R G i ∪ B.image (insert i) := by
    intro X x
    obtain ⟨a,b⟩ := mem_sdiff.mp x
    obtain ⟨d,h⟩ := mem_filter.mp a
    by_cases r : X ∈ R
    · by_cases v : X.erase i ∈ A
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨r,h⟩,b⟩,v⟩))
      exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨p.up (p.erase i hi _ r b),v⟩,notMem_erase _ _⟩,insert_erase h⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨d,r⟩))
  exact (card_le_card q).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_image_le))



noncomputable def excess (D A : CubeFamily α) (G : α → CubeFamily α) (i : α) : ℝ :=
  mark i D + #(withoutCol A i) - #(G i)

lemma mark_split (D : CubeFamily α) (i : α) :
    mark i D = (#(col D i):ℝ) - #(withoutCol D i) := by
  have v : (#(col D i):ℝ) + #(withoutCol D i) = #D := by exact_mod_cast col_withoutCol D i
  rw [mark_eq]
  change 2*(#(col D i):ℝ)-_ = _
  linarith only [v]

lemma cast_sdiff (h : A ⊆ D) : (#(D \ A):ℝ) = #D - (#A:ℝ) := by
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

lemma Upper.formula (p : Upper V A R D G) (hi : i ∈ V) :
    excess D A G i = (#(col D i \ G i):ℝ) - #(withoutCol (D \ A) i) := by
  have q : G i ⊆ col D i := fun X x => mem_filter.mpr ⟨p.fit i hi x,p.atCol i hi X x⟩
  have r : withoutCol A i ⊆ withoutCol D i :=
    filter_subset_filter _ (p.inside.trans p.up)
  have v : withoutCol (D \ A) i = withoutCol D i \ withoutCol A i := by
    ext
    simp only [withoutCol,mem_filter,mem_sdiff]
    tauto
  rw [excess,mark_split,v,cast_sdiff q,cast_sdiff r]
  ring

lemma Upper.excess_one (p : Upper V A R D G) (hi : i ∈ V) :
    excess D A G i - ((#D:ℝ)-#R) ≤ #(lone A R G i) := by
  have q := Nat.cast_le (α:=ℝ) |>.mpr (p.recover hi)
  push_cast at q
  rw [cast_sdiff p.up] at q
  rw [p.formula hi]
  linarith only [q]

theorem Upper.excess_sum (p : Upper V A R D G) (w : S ⊆ V) :
    ∑ i ∈ S, (excess D A G i - ((#D:ℝ)-#R)) ≤ (#R:ℝ)-#A := by
  rw [← cast_sdiff p.inside]
  exact (sum_le_sum fun _ x => p.excess_one (w x)).trans (by exact_mod_cast p.lone_card w)


end Frankl.QuarterFC
