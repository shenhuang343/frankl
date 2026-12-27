module

public import Frankl.Arrows
public import Mathlib.Algebra.Ring.Parity

/-!
# Minimal rows in a first-section ideal

Each row separates its own elements by intersection with rows of
the full family. If only one atom is present, toggling its bit pairs
the generators of any row other than the empty set and the atom.
-/

@[expose] public section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {A D : CubeFamily α}
variable {X : Finset α} {i : α}

/-- Separation is only required for elements in the same row.
This permits inactive columns in an ideal. -/
def LocalSep (A : CubeFamily α) : Prop :=
  ∀ X ∈ A, ∀ i ∈ X, ∀ j ∈ X, (∀ Y ∈ A, i ∈ Y ↔ j ∈ Y) → i = j

theorem LocalSep.inherit (h : Closed D)
    (sep : ∀ i j : α, (∀ Y ∈ D, i ∈ Y ↔ j ∈ Y) → i = j)
    (part : A ⊆ D) (down : ∀ X ∈ A, ∀ Y ∈ D, Y ⊆ X → Y ∈ A) :
    LocalSep A := by
  intro X hx i hi j hj eq
  apply sep
  intro Y hy
  have m := eq (X ∩ Y) (down X hx _ (h X (part hx) Y hy) inter_subset_left)
  simpa only [mem_inter,hi,hj,true_and] using m

theorem LocalSep.singleton (sep : LocalSep A) (h : Closed A)
    (hx : X ∈ A) (nx : X.Nonempty) : ∃ i ∈ X, ({i} : Finset α) ∈ A := by
  let T := A.filter (fun Y => Y ⊆ X ∧ Y.Nonempty)
  have n : T.Nonempty := ⟨X,mem_filter.mpr ⟨hx,Subset.rfl,nx⟩⟩
  obtain ⟨Y,hy,mini⟩ := exists_min_image T card n
  obtain ⟨ay,sub,ny⟩ := mem_filter.mp hy
  obtain ⟨i,hi⟩ := ny
  have eq (Z) (hz : Z ∈ A) (nz : (Y ∩ Z).Nonempty) : Y ⊆ Z := by
    have m := mini (Y ∩ Z)
      (mem_filter.mpr ⟨h Y ay Z hz,inter_subset_left.trans sub,nz⟩)
    have e := eq_of_subset_of_card_le inter_subset_left m
    exact fun x hxy => (mem_inter.mp (show x ∈ Y ∩ Z by rwa [e])).2
  have s : Y = {i} := by
    ext j
    rw [mem_singleton]
    constructor
    · intro hj
      apply sep Y ay j hj i hi
      intro Z hz
      exact ⟨fun jz => eq Z hz ⟨j,mem_inter.mpr ⟨hj,jz⟩⟩ hi,
        fun iz => eq Z hz ⟨i,mem_inter.mpr ⟨hi,iz⟩⟩ hj⟩
    · rintro rfl
      exact hi
  exact ⟨i,sub hi,s ▸ ay⟩

theorem empty_class (A : CubeFamily α) : gens A ∅ = {∅} := by
  ext y
  rw [mem_gens,mem_singleton]
  exact ⟨fun p => subset_empty.mp p.1, by rintro rfl; exact ⟨Subset.rfl,fun _ _ _ => empty_subset _⟩⟩

theorem singleton_class (emp : ∅ ∈ A) (i : α) : gens A {i} = {{i}} := by
  ext y
  rw [mem_gens,mem_singleton]
  constructor
  · rintro ⟨sub,cl⟩
    have z : i ∈ y := by
      by_contra miss
      have e : y ⊆ ∅ := fun _ h => (miss ((mem_singleton.mp (sub h)) ▸ h)).elim
      exact notMem_empty i (cl ∅ emp e (mem_singleton_self i))
    exact Subset.antisymm sub (singleton_subset_iff.mpr z)
  · rintro rfl
    exact ⟨Subset.rfl,fun _ _ e => e⟩


theorem LocalSep.even_generators (sep : LocalSep A) (h : Closed A)
    (atom : ({i} : Finset α) ∈ A) (uniq : ∀ j : α, ({j} : Finset α) ∈ A → j = i)
    (row : X ∈ A) (ne : X.Nonempty) (other : X ≠ {i}) :
    Even #(gens A X) := by
  have contains (Y) (hy : Y ∈ A) (ny : Y.Nonempty) : i ∈ Y := by
    obtain ⟨j,hj,s⟩ := sep.singleton h hy ny
    exact uniq j s ▸ hj
  have ins (x) (hx : x ∈ gens A X) : insert i x ∈ gens A X := by
    obtain ⟨sub,cl⟩ := mem_gens.mp hx
    exact mem_gens.mpr ⟨insert_subset_iff.mpr ⟨contains X row ne,sub⟩,
      fun Y hy inc => cl Y hy ((subset_insert i x).trans inc)⟩
  have del (x) (hx : x ∈ gens A X) : x.erase i ∈ gens A X := by
    obtain ⟨sub,cl⟩ := mem_gens.mp hx
    have nz : (x.erase i).Nonempty := by
      by_contra hn
      have cut : x ⊆ {i} := by
        intro j hj
        rw [mem_singleton]
        by_contra bad
        exact hn ⟨j,mem_erase.mpr ⟨bad,hj⟩⟩
      exact other (Subset.antisymm (cl _ atom cut) (singleton_subset_iff.mpr (contains X row ne)))
    refine mem_gens.mpr ⟨(erase_subset _ _).trans sub,?_⟩
    intro Y hy inc
    have iy := contains Y hy (nz.mono inc)
    apply cl _ hy
    intro j hj
    by_cases e : j=i
    · exact e ▸ iy
    exact inc (mem_erase.mpr ⟨e,hj⟩)
  let G := gens A X
  have eq : #(G.filter fun y => i ∉ y) = #(G.filter fun y => i ∈ y) := by
    apply card_bij (fun x _ => insert i x)
    · exact fun x hx => mem_filter.mpr ⟨ins _ (mem_filter.mp hx).1, mem_insert_self _ _⟩
    · intro a ha b hb e
      have s := congrArg (fun q => q.erase i) e
      simpa only [erase_insert (mem_filter.mp ha).2,erase_insert (mem_filter.mp hb).2] using s
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    exact ⟨y.erase i,mem_filter.mpr ⟨del _ a,notMem_erase _ _⟩,insert_erase b⟩
  have add := card_filter_add_card_filter_not (s:=G) (fun y => i ∈ y)
  rw [eq] at add
  exact ⟨_,add.symm⟩

end Frankl
