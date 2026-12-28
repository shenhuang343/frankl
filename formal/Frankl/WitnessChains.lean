module

public import Frankl.Transversal

/-!
# Witness chains for extensions of a row

The chain argument uses a minimum transversal after removing the
singleton extensions. Unions with different traces are distinct.
-/
@[expose] public section
namespace Frankl.WitnessChains
open Finset LocalWeights Transversal

variable {α : Type*} [DecidableEq α] {V A K L T E U B : Finset α}
  {P : Finset (Finset α)} {w : α → Finset α}

def Ext (P : Finset (Finset α)) (A K : Finset α) :=
  K.powerset.filter (fun X => A ∪ X ∈ P)

lemma ext_mem : U ∈ Ext P A K ↔ U ⊆ K ∧ A ∪ U ∈ P := by
  simp [Ext]

lemma ext_joined (hp : Joined P) (A K : Finset α) : Joined (Ext P A K) := by
  intro X hx Y hy
  obtain ⟨sx,px⟩ := ext_mem.mp hx
  obtain ⟨sy,py⟩ := ext_mem.mp hy
  apply ext_mem.mpr
  have eq : (A ∪ X) ∪ (A ∪ Y) = A ∪ (X ∪ Y) := by ext; simp; tauto
  exact ⟨union_subset sx sy,eq ▸ hp _ px _ py⟩

lemma ext_least (P : Finset (Finset α)) (A K : Finset α) :
    ∃ T ⊆ K, Least (Ext P A K) T :=
  choose_least (filter_subset _ _)

/-- Hits inside A, hits in the extension, and the excluded positions
together meet every nonempty row. -/
lemma combine (hp : Joined P) (ha : A ∈ P) (sub : P ⊆ V.powerset)
    (inside : Cover (internal P A) B) (outside : Cover (Ext P A K) T) :
    Cover P ((V \ (A ∪ K)) ∪ (B ∪ T)) := by
  intro X hx ne
  by_cases ok : X ⊆ A
  · obtain ⟨i,ix,ib⟩ := inside X (mem_filter.mpr ⟨hx,ok⟩) ne
    exact ⟨i,ix,mem_union_right _ (mem_union_left _ ib)⟩
  by_cases has : X ⊆ A ∪ K
  · have sk : X \ A ⊆ K := by
      intro i hi
      obtain ⟨ix,ia⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (has ix)).resolve_left ia
    have eq : A ∪ (X \ A) = A ∪ X := by ext; simp
    have ex : X \ A ∈ Ext P A K := ext_mem.mpr ⟨sk,by rw [eq]; exact hp A ha X hx⟩
    obtain ⟨i,ix,ia⟩ := not_subset.mp ok
    have nz : X \ A ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨i,mem_sdiff.mpr ⟨ix,ia⟩⟩
    obtain ⟨j,hj,jt⟩ := outside _ ex nz
    exact ⟨j,(mem_sdiff.mp hj).1,mem_union_right _ (mem_union_right _ jt)⟩
  obtain ⟨i,ix,out⟩ := not_subset.mp has
  exact ⟨i,ix,mem_union_left _ (mem_sdiff.mpr ⟨mem_powerset.mp (sub hx) ix,out⟩)⟩

theorem hit_bound (hp : Joined P) (ha : A ∈ P) (sub : P ⊆ V.powerset)
    (inside : Cover (internal P A) B) (outside : Cover (Ext P A K) T)
    {d : ℕ} (atLeast : ∀ Z, Cover P Z → d ≤ #Z) :
    d ≤ #(V \ (A ∪ K)) + #B + #T := by
  have h := atLeast _ (combine hp ha sub inside outside)
  have u := card_union_le (V \ (A ∪ K)) (B ∪ T)
  have v := card_union_le B T
  omega

def singles (P : Finset (Finset α)) (A K : Finset α) :=
  K.filter fun i => A ∪ {i} ∈ P

lemma single_sub (P : Finset (Finset α)) (A K : Finset α) : singles P A K ⊆ K :=
  filter_subset _ _

lemma cube (hp : Joined P) (ha : A ∈ P) (sb : B ⊆ singles P A K) :
    B ∈ Ext P A K := by
  induction B using Finset.induction_on with
  | empty => simpa [ext_mem] using ha
  | @insert i B _ ih =>
    obtain ⟨ik,mem⟩ := mem_filter.mp (sb (mem_insert_self i B))
    have hi : {i} ∈ Ext P A K := ext_mem.mpr ⟨singleton_subset_iff.mpr ik,mem⟩
    simpa using ext_joined hp A K _ hi _ (ih ((subset_insert i B).trans sb))

lemma nontrivial (hx : U ∈ Ext P A (K \ singles P A K)) (one : U.Nonempty) :
    2 ≤ #U := by
  obtain ⟨sub,mem⟩ := ext_mem.mp hx
  by_contra! no
  have eq : #U = 1 := by have := card_pos.mpr one; omega
  obtain ⟨i,rfl⟩ := card_eq_one.mp eq
  obtain ⟨ik,out⟩ := mem_sdiff.mp (sub (mem_singleton_self i))
  exact out (mem_filter.mpr ⟨ik,mem⟩)

/-- A selected witness union can be combined with every subset of
the available singleton extensions. -/
theorem realizes (hp : Joined P) (ha : A ∈ P)
    (hw : Private (Ext P A (K \ singles P A K)) T w)
    (su : U ⊆ T) (sb : B ⊆ singles P A K) :
    (U.biUnion w) ∪ B ∈ Ext P A K := by
  have hb := cube hp ha sb
  by_cases ne : U.Nonempty
  · have p := union_mem (ext_joined hp A _) hw su ne
    obtain ⟨s,h⟩ := ext_mem.mp p
    exact ext_joined hp A K _ (ext_mem.mpr ⟨s.trans sdiff_subset,h⟩) _ hb
  simp [not_nonempty_iff_eq_empty.mp ne,hb]

lemma sub (hw : Private (Ext P A (K \ L)) T w) (su : U ⊆ T) :
    U.biUnion w ⊆ K \ L := by
  intro i hi
  obtain ⟨j,ju,ij⟩ := mem_biUnion.mp hi
  exact (ext_mem.mp (hw j (su ju)).1).1 ij

theorem recover (hw : Private (Ext P A (K \ L)) T w) (st : T ⊆ K \ L)
    (su : U ⊆ T) (sb : B ⊆ L) :
    ((U.biUnion w ∪ B) ∩ T, (U.biUnion w ∪ B) ∩ L) = (U, B) := by
  have tx := trace hw su
  have sl := sub hw su
  apply Prod.ext
  · change (U.biUnion w ∪ B) ∩ T = U
    ext i
    have a : i ∈ T → i ∉ B := fun h hi => (mem_sdiff.mp (st h)).2 (sb hi)
    have b := Finset.ext_iff.mp tx i
    simp only [mem_inter,mem_union] at *
    tauto
  · change (U.biUnion w ∪ B) ∩ L = B
    ext i
    have a : i ∈ U.biUnion w → i ∉ L := fun h => (mem_sdiff.mp (sl h)).2
    have b : i ∈ B → i ∈ L := fun h => sb h
    simp only [mem_inter,mem_union]
    tauto


def shift (w : α → Finset α) (T U : Finset α) := #(U.biUnion w \ T)

lemma shift_mono {U' : Finset α} (inc : U ⊆ U') : shift w T U ≤ shift w T U' := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,ot⟩ := mem_sdiff.mp hi
  obtain ⟨j,hj,ij⟩ := mem_biUnion.mp hi
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,inc hj,ij⟩,ot⟩

theorem shift_lower (hw : Private (Ext P A (K \ singles P A K)) T w)
    (su : U ⊆ T) (ne : U.Nonempty) : 1 ≤ shift w T U := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨mem,self,unq⟩ := hw i (su hi)
  have large := nontrivial mem ⟨i,self⟩
  have miss : ¬ w i ⊆ T := by
    intro incl
    have s : w i ⊆ {i} := fun j hj => mem_singleton.mpr (unq j (incl hj) hj)
    have c := card_le_card s
    simp at c
    omega
  obtain ⟨j,hj,ot⟩ := not_subset.mp miss
  exact card_pos.mpr ⟨j,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hj⟩,ot⟩⟩

theorem shift_upper (hw : Private (Ext P A (K \ L)) T w)
    (st : T ⊆ K \ L) (sl : L ⊆ K) (su : U ⊆ T) :
    shift w T U + #T + #L ≤ #K := by
  have small : U.biUnion w \ T ⊆ (K \ L) \ T := by
    intro i hi
    obtain ⟨hu,ot⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨sub hw su hu,ot⟩
  have := card_le_card small
  have a := card_sdiff_add_card_eq_card st
  have b := card_sdiff_add_card_eq_card sl
  unfold shift
  omega

theorem row_size (hw : Private (Ext P A (K \ L)) T w)
    (su : U ⊆ T) (sb : B ⊆ L) :
    #(U.biUnion w ∪ B) = #U + shift w T U + #B := by
  have hu := sub hw su
  have dis : Disjoint (U.biUnion w) B := by
    exact disjoint_left.mpr (fun _ hx hb => (mem_sdiff.mp (hu hx)).2 (sb hb))
  have c := card_sdiff_add_card_inter (U.biUnion w) T
  rw [trace hw su] at c
  rw [card_union_of_disjoint dis]
  unfold shift
  omega

end Frankl.WitnessChains
