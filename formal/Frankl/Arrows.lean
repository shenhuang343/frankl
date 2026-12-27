module

public import Frankl.Faces
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max

/-!
# Generator classes and all arrows with a fixed destination
A generator is represented by a subset with the specified least closure.
-/

@[expose] public section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {A : CubeFamily α}
variable {X Y Z y : Finset α} {i : α}

def Closed (A : CubeFamily α) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, X ∩ Y ∈ A

def gens (A : CubeFamily α) (X : Finset α) :=
  X.powerset.filter fun y => ∀ Z ∈ A, y ⊆ Z → X ⊆ Z

theorem mem_gens : y ∈ gens A X ↔ y ⊆ X ∧ ∀ Z ∈ A, y ⊆ Z → X ⊆ Z := by
  simp only [gens, mem_filter, mem_powerset]

theorem gen_pos (A : CubeFamily α) (X : Finset α) : 0 < #(gens A X) := by
  exact card_pos.mpr ⟨X,mem_gens.mpr ⟨Subset.rfl,fun _ _ h => h⟩⟩

theorem gen_unique (hx : X ∈ A) (hy : Y ∈ A)
    (a : y ∈ gens A X) (b : y ∈ gens A Y) : X = Y :=
  Subset.antisymm ((mem_gens.mp a).2 _ hy (mem_gens.mp b).1)
    ((mem_gens.mp b).2 _ hx (mem_gens.mp a).1)

theorem Closed.gen_exists (h : Closed A) (w : ∃ W ∈ A, y ⊆ W) :
    ∃ X ∈ A, y ∈ gens A X := by
  obtain ⟨W,hW,hy⟩ := w
  let T := A.filter fun Z => y ⊆ Z
  have hw : T.Nonempty := ⟨W,mem_filter.mpr ⟨hW,hy⟩⟩
  obtain ⟨X,hX,hm⟩ := exists_min_image T card hw
  obtain ⟨ha,hs⟩ := mem_filter.mp hX
  refine ⟨X,ha,mem_gens.mpr ⟨hs,?_⟩⟩
  intro Z hz sy
  have z : X ∩ Z ∈ T := mem_filter.mpr ⟨h X ha Z hz, subset_inter hs sy⟩
  have e := eq_of_subset_of_card_le inter_subset_left (hm _ z)
  exact e ▸ (show X ∩ Z ⊆ Z from inter_subset_right)

def arrows (A : CubeFamily α) (Z : Finset α) (i : α) :=
  A.filter fun X => i ∉ X ∧ insert i X ∈ gens A Z

theorem mem_arrows : X ∈ arrows A Z i ↔ X ∈ A ∧ i ∉ X ∧ insert i X ∈ gens A Z :=
  mem_filter

theorem arrow_image_iff (hz : Z ∈ A) (hx : X ∈ A) (h : y ∈ gens A X) (hi : i ∉ X) :
    X ∈ arrows A Z i ↔ insert i y ∈ gens A Z := by
  rw [mem_arrows]
  obtain ⟨sub,cl⟩ := mem_gens.mp h
  constructor
  · rintro ⟨_,_,a⟩
    obtain ⟨h1,h2⟩ := mem_gens.mp a
    refine mem_gens.mpr ⟨(insert_subset_insert i sub).trans h1,?_⟩
    intro W hw w
    obtain ⟨a,b⟩ := insert_subset_iff.mp w
    exact h2 W hw (insert_subset_iff.mpr ⟨a,cl W hw b⟩)
  · intro a
    obtain ⟨h1,h2⟩ := mem_gens.mp a
    -- This direction uses Z ∈ A to restrict the lower closure.
    have z : X ⊆ Z := cl Z hz (insert_subset_iff.mp h1).2
    refine ⟨hx,hi,mem_gens.mpr ⟨insert_subset_iff.mpr ⟨(insert_subset_iff.mp h1).1,z⟩,?_⟩⟩
    exact fun W hw w => h2 W hw ((insert_subset_insert i sub).trans w)

def extra (i : α) (X Z : Finset α) := Z \ insert i X

theorem arrow_extra (i : α) (Z : Finset α) (h : y ∈ gens A X) :
    (Z \ y) \ insert i X = extra i X Z := by
  have sub := (mem_gens.mp h).1
  ext j
  simp only [mem_sdiff,mem_insert,extra]
  have : j ∈ y → j ∈ X := fun r => sub r
  tauto


/-- For a fixed upper closure, at most one lower generator corresponds
to any upper generator with the new bit present. -/
theorem arrows_total (hz : Z ∈ A) (i : α) :
    ∑ X ∈ arrows A Z i, #(gens A X) ≤ #(gens A Z) := by
  let S := (arrows A Z i).biUnion (gens A)
  have pair : (↑(arrows A Z i) : Set (Finset α)).PairwiseDisjoint (gens A) := by
    intro X hx Y hy ne
    exact disjoint_left.mpr fun _ h1 h2 =>
      ne (gen_unique (mem_arrows.mp hx).1 (mem_arrows.mp hy).1 h1 h2)
  have miss (y : Finset α) (hy : y ∈ S) : i ∉ y := by
    obtain ⟨X,hx,gy⟩ := mem_biUnion.mp hy
    exact fun e => (mem_arrows.mp hx).2.1 ((mem_gens.mp gy).1 e)
  have sub : S.image (insert i) ⊆ gens A Z := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨X,hX,gx⟩ := mem_biUnion.mp hx
    exact (arrow_image_iff hz (mem_arrows.mp hX).1 gx (mem_arrows.mp hX).2.1).mp hX
  have inj : Set.InjOn (insert i) (↑S : Set (Finset α)) := by
    intro x hx y hy e
    have hh := congrArg (fun w : Finset α => w.erase i) e
    simpa only [erase_insert (miss x hx), erase_insert (miss y hy)] using hh
  rw [← card_biUnion pair, ← card_image_of_injOn inj]
  exact card_le_card sub

theorem arrow_empty (hi : i ∈ Z) (row : Z.erase i ∈ A) :
    Z.erase i ∈ arrows A Z i ∧ #(extra i (Z.erase i) Z) = 0 := by
  rw [mem_arrows,extra,insert_erase hi]
  exact ⟨⟨row, notMem_erase i Z, mem_gens.mpr ⟨Subset.rfl,fun _ _ h => h⟩⟩,
    by simp⟩

/-- Adjoin extra bits independently to generators in the lower class. -/
theorem arrow_count (hz : Z ∈ A) (a : X ∈ arrows A Z i) :
    #(gens A X) * 2^#(extra i X Z) ≤ #((gens A Z).filter fun y => i ∈ y) := by
  let M := gens A X ×ˢ (extra i X Z).powerset
  let push (p : Finset α × Finset α) := insert i p.1 ∪ p.2
  obtain ⟨hx,hi,_⟩ := mem_arrows.mp a
  have shape {p} (h : p ∈ M) : p.1 ⊆ X ∧ p.2 ⊆ Z \ insert i X :=
    ⟨(mem_gens.mp (mem_product.mp h).1).1, mem_powerset.mp (mem_product.mp h).2⟩
  have undo (p) (h : p ∈ M) :
      push p ∩ X = p.1 ∧ push p \ insert i X = p.2 := by
    obtain ⟨lo,up⟩ := shape h
    constructor <;> ext j <;> simp only [push,mem_sdiff,mem_union,mem_insert,mem_inter] <;>
      have r : j ∈ p.1 → j ∈ X := fun t => lo t
    all_goals
      have s : j ∈ p.2 → ¬(j=i ∨ j ∈ X) := by
        intro hj
        simpa only [mem_insert] using (mem_sdiff.mp (up hj)).2
      by_cases e : j = i
      · subst j; tauto
      · tauto
  have inj : Set.InjOn push (↑M : Set (Finset α × Finset α)) := by
    intro p hp q hq e
    have u := undo p hp
    rw [e] at u
    exact Prod.ext (u.1.symm.trans (undo q hq).1) (u.2.symm.trans (undo q hq).2)
  have sub : M.image push ⊆ (gens A Z).filter fun y => i ∈ y := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have gen := (arrow_image_iff hz hx (mem_product.mp hp).1 hi).mp a
    obtain ⟨sub,force⟩ := mem_gens.mp gen
    exact mem_filter.mpr ⟨mem_gens.mpr ⟨union_subset sub ((shape hp).2.trans sdiff_subset),
      fun D hd inc => force D hd (subset_union_left.trans inc)⟩,
      mem_union_left _ (mem_insert_self _ _)⟩
  have size := card_le_card sub
  rwa [card_image_of_injOn inj, show #M = _ from card_product _ _, card_powerset] at size


/-- If the deleted row is absent, there is an additional injection into
the other face. Intersection closure is essential for this step. -/
theorem arrow_count_extra (h : Closed A) (hz : Z ∈ A)
    (a : X ∈ arrows A Z i) (absent : Z.erase i ∉ A) :
    #(gens A X) * (2^#(extra i X Z)+1) ≤ #(gens A Z) := by
  let push (y : Finset α) := y ∪ extra i X Z
  obtain ⟨hx,hi,gen⟩ := mem_arrows.mp a
  have sub := (insert_subset_iff.mp (mem_gens.mp gen).1).2
  have cut (y : Finset α) (hy : y ∈ gens A X) : push y ∩ X = y := by
    ext j
    have inc : j ∈ y → j ∈ X := fun hj => (mem_gens.mp hy).1 hj
    simp only [push, extra,mem_inter,mem_union,mem_sdiff,mem_insert]
    tauto
  have inj : Set.InjOn push (↑(gens A X) : Set (Finset α)) := by
    intro y hy z he e
    rw [← cut y hy, ← cut z he,e]
  have map : (gens A X).image push ⊆ (gens A Z).filter fun y => i ∉ y := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨inc,cl⟩ := mem_gens.mp hy
    refine mem_filter.mpr ⟨mem_gens.mpr ⟨union_subset (inc.trans sub) sdiff_subset,?_⟩,?_⟩
    · intro D hd hw
      have xd := cl D hd (subset_union_left.trans hw)
      have del : Z.erase i ⊆ D := by
        intro j hj
        by_cases r : j ∈ X
        · exact xd r
        · exact hw (mem_union_right _ (mem_sdiff.mpr ⟨mem_of_mem_erase hj,
            fun q => (mem_insert.mp q).elim (ne_of_mem_erase hj) r⟩))
      by_cases member : i ∈ D
      · exact fun j hj => by
          by_cases e : j=i
          · exact e ▸ member
          · exact del (mem_erase.mpr ⟨e,hj⟩)
      · exfalso
        apply absent
        have e : Z.erase i = Z ∩ D := Subset.antisymm
          (subset_inter (erase_subset _ _) del)
          (subset_erase.mpr ⟨inter_subset_left, fun z => member (mem_inter.mp z).2⟩)
        rw [e]
        exact h _ hz _ hd
    · have miss : i ∉ y := fun t => hi (inc t)
      simp [push, extra, miss]
  have m := card_le_card map
  rw [card_image_of_injOn inj] at m
  have t := Nat.add_le_add (arrow_count hz a) m
  rw [card_filter_add_card_filter_not] at t
  rwa [Nat.mul_add, Nat.mul_one]

end Frankl
