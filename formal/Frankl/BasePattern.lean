module
public import Frankl.Projection
public import Mathlib.Tactic.Linarith

/-!
# Projections at complete edges

The union with a fixed base encodes the part of a missing row that
lies outside this base. This bounds all missing rows, even those
without a corresponding upper neighbour.
-/
@[expose] public section
namespace Frankl.BasePattern
open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {i : α} {A B X : Finset α}

def without (F : Finset (Finset α)) (i : α) := F.filter (fun A => i ∉ A)
def bases (F : Finset (Finset α)) (i : α) :=
  (without F i).filter (fun A => insert i A ∈ F)
def above (F : Finset (Finset α)) (i : α) (B : Finset α) :=
  (bases F i).filter (fun A => B ⊆ A)

lemma missing : X ∈ without F i ↔ X ∈ F ∧ i ∉ X := mem_filter

lemma both : A ∈ bases F i ↔ (A ∈ F ∧ i ∉ A) ∧ insert i A ∈ F := by
  simp only [bases,mem_filter,missing]

lemma join {X : Finset α} (hc : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F)
    (ha : A ∈ bases F i) (hx : X ∈ without F i) :
    X ∪ A ∈ above F i A := by
  obtain ⟨⟨a,b⟩,c⟩ := both.mp ha
  obtain ⟨x,y⟩ := missing.mp hx
  refine mem_filter.mpr ⟨both.mpr ⟨⟨hc X x A a,?_⟩,?_⟩,subset_union_right⟩
  · simp [y,b]
  · simpa [union_insert] using hc X x (insert i A) c

lemma recover (X A : Finset α) : (X ∪ A) \ A = X \ A := by
  ext z
  simp

theorem shadows (hc : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F)
    (ha : A ∈ bases F i) :
    ((without F i).image (fun X => X \ A)) = (above F i A).image (fun X => X \ A) := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨x ∪ A,join hc ha hx,recover _ _⟩
  · exact image_mono _ ((filter_subset _ _).trans (filter_subset _ _))

theorem injective (ha : A ⊆ X) (hb : A ⊆ B) (he : X \ A = B \ A) : X=B := by
  have a := sdiff_union_of_subset ha
  have b := sdiff_union_of_subset hb
  rw [he] at a
  exact a.symm.trans b

theorem exact_count (hc : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F)
    (ha : A ∈ bases F i) :
    #((without F i).image (fun X => X \ A)) = #(above F i A) := by
  rw [shadows hc ha]
  apply card_image_of_injOn
  intro x hx y hy h
  exact injective (mem_filter.mp hx).2 (mem_filter.mp hy).2 h

theorem bound (hc : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F)
    (ha : A ∈ bases F i) :
    #(without F i) ≤ 2^#A * #(above F i A) := by
  rw [← card_powerset,← card_product]
  apply card_le_card_of_injOn (fun X => (X ∩ A,X ∪ A))
  · intro x hx
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,join hc ha hx⟩
  · intro x _ y _ he
    obtain ⟨u,v⟩ := Prod.mk.inj he
    have a : x \ A = y \ A := by rw [← recover x A,v,recover]
    exact (sdiff_union_inter x A).symm.trans
      ((congrArg₂ (· ∪ ·) a u).trans (sdiff_union_inter y A))

lemma rank {k t : ℕ} (hc : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F)
    (ha : A ∈ bases F i) (hk : #(above F i A) ≤ k)
    (ht : 2^t*k < #(without F i)) : t < #A := by
  by_contra! h
  exact ht.not_ge ((bound hc ha).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) h) hk))

theorem five (hc : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F) (ha : A ∈ bases F i)
    (he : #(bases F i) ≤ 5) (hm : 321 ≤ #(without F i)) : 6 < #A :=
  rank (k:=5) hc ha ((card_le_card (filter_subset _ _)).trans he)
    (lt_of_lt_of_le (by decide : 2^6*5 < 321) hm)

end Frankl.BasePattern
