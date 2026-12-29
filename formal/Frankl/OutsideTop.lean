module

public import Frankl.SplitPairs

/-!
# Rows with maximal trace outside the short blocks
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def outside (H : CubeFamily α) (V : Finset α) := supportOf H \ V

lemma outside_disjoint (H : CubeFamily α) (V : Finset α) :
    Disjoint (outside H V) V := disjoint_sdiff.symm

lemma outside_max (x : X ∈ H) (V : Finset α) : X \ V ⊆ outside H V :=
  sdiff_subset_sdiff (support_in x) Subset.rfl

lemma holds_support (c : Joined H) (u : ∅ ∈ H) (s : A ⊆ H) : supportOf A ∈ H := by
  induction A using Finset.induction_on with
  | empty => simpa [supportOf] using u
  | @insert X A _ ih =>
    obtain ⟨x,a⟩ := insert_subset_iff.mp s
    rw [support_insert]
    exact c X x _ (ih a)

lemma System.upper (h : System C H i j) :
    outside H (board C i j) ∪ {i,j} ∈ H := by
  have m := h.subtract (A:=C) Subset.rfl (holds_support h.closed h.empty (A:=H) Subset.rfl)
  have k : supportOf H \ supportOf C = outside H (board C i j) ∪ {i,j} := by
    have a := support_in h.pair
    ext l
    have f : l ∈ ({i,j} : Finset α) → l ∈ supportOf H := fun g => a g
    have v : l ∈ ({i,j} : Finset α) → l ∉ supportOf C :=
      fun g => disjoint_left.mp h.sep g
    simp only [outside,board,mem_union,mem_sdiff]
    tauto
  rwa [k] at m

lemma join_top (c : Joined H) (y : Y ∈ H) (p : ∀ l ∈ U, Y ∪ {l} ∈ H)
    (a : X ⊆ U) : Y ∪ X ∈ H := by
  induction X using Finset.induction_on with
  | empty => simpa using y
  | @insert l X _ ih =>
    obtain ⟨u,b⟩ := insert_subset_iff.mp a
    have f : Y ∪ {l} ∪ (Y ∪ X) = Y ∪ insert l X := by
      ext
      simp only [mem_union,mem_insert,mem_singleton]
      tauto
    exact f ▸ c _ (p l u) _ (ih b)

lemma upper_bound (x : X ∈ H) (U W : Finset α) :
    X \ U ⊆ outside H (W ∪ U) ∪ W := by
  intro l v
  obtain ⟨a,b⟩ := mem_sdiff.mp v
  by_cases t : l ∈ W
  · exact mem_union_right _ t
  exact mem_union_left _ (mem_sdiff.mpr ⟨support_in x a,by simp [t,b]⟩)

theorem Split.all_present (h : Split C H i j) (u : X ⊆ supportOf C) :
    outside H (board C i j) ∪ {i,j} ∪ X ∈ H := by
  apply join_top h.closed h.upper _ u
  intro l hl
  obtain ⟨W,w,r⟩ := support_mem.mp hl
  obtain ⟨Y,y,t⟩ := h.witness w r
  rw [← t]
  exact h.preserve_one w y h.upper (upper_bound y _ _)

lemma System.top_print (h : System C H i j) (X : Finset α) :
    X \ supportOf C = X \ board C i j ∪ (X ∩ {i,j}) := by
  ext l
  have t : l ∈ ({i,j} : Finset α) → l ∉ supportOf C :=
    fun v => disjoint_left.mp h.sep v
  simp only [mem_sdiff,mem_union,mem_inter,board]
  tauto


end Frankl.SharpRay
