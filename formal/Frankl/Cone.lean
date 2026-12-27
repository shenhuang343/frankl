module

public import Frankl.First

/-!
# Equal columns above a prefix

A minimal nonempty tail forces its elements to coincide in every row
above the prefix. The row witnessing minimality may be in a section of
an ideal. It is enough to check minimality below that one row.
-/

@[expose] public section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {D : CubeFamily α}
variable {P Q X : Finset α} {i j : α}

def AboveAtom (D : CubeFamily α) (P X : Finset α) : Prop :=
  X ∈ D ∧ P ⊂ X ∧ ∀ Y ∈ D, P ⊆ Y → Y ⊆ X → Y = P ∨ Y = X

theorem AboveAtom.linked (h : Closed D) (a : AboveAtom D P X)
    (hi : i ∈ X \ P) (hj : j ∈ X \ P) (Y : Finset α) (hy : Y ∈ D) (above : P ⊆ Y) :
    i ∈ Y ↔ j ∈ Y := by
  have dich := a.2.2 (X ∩ Y) (h X a.1 Y hy) (subset_inter a.2.1.1 above) inter_subset_left
  obtain ⟨u,v⟩ := mem_sdiff.mp hi
  obtain ⟨w,z⟩ := mem_sdiff.mp hj
  rcases dich with e|e
  · exact ⟨fun q => (v (e ▸ (mem_inter.mpr ⟨u,q⟩ : i ∈ X ∩ Y))).elim,
      fun q => (z (e ▸ (mem_inter.mpr ⟨w,q⟩ : j ∈ X ∩ Y))).elim⟩
  · have sub : X ⊆ Y := fun k hk => (mem_inter.mp (show k ∈ X ∩ Y by rwa [e])).2
    exact ⟨fun _ => sub w,fun _ => sub u⟩

theorem AboveAtom.no_section (h : Closed D) (a : AboveAtom D P X)
    (hi : i ∈ X \ P) (hj : j ∈ X \ P)
    (pq : P ⊆ Q) (has : i ∈ Q) :
    ¬∃ Y ∈ D, Q ⊆ Y ∧ j ∉ Y := by
  rintro ⟨Y,hy,s,miss⟩
  exact miss ((a.linked h hi hj Y hy (pq.trans s)).mp (s has))

theorem AboveAtom.no_empty_tail (h : Closed D) (a : AboveAtom D P X)
    (hi : i ∈ X \ P) (hj : j ∈ X \ P) (pq : P ⊆ Q)
    (has : i ∈ Q) (miss : j ∉ Q) : Q ∉ D :=
  fun row => a.no_section h hi hj pq has ⟨Q,row,Subset.rfl,miss⟩

theorem AboveAtom.no_singleton_tail (h : Closed D) (a : AboveAtom D P X)
    (hi : i ∈ X \ P) (hj : j ∈ X \ P) (pq : P ⊆ Q)
    (diff : j ≠ i) (miss : j ∉ Q) : insert i Q ∉ D :=
  a.no_empty_tail h hi hj (pq.trans (subset_insert i Q)) (mem_insert_self i Q)
    (fun hj' => miss ((mem_insert.mp hj').resolve_left diff))

end Frankl
