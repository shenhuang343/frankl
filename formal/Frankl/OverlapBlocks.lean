module

public import Frankl.OverlapLayout

/-!
# Joining exterior labels in an equality layout
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α}

lemma block_kind (v : (X,B) ∈ blocks Z g) : B=core ∨ B=cube ∨ choices B := by
  rcases mem_blocks.mp v with h|h|h
  · exact .inl h.2
  · exact .inr (.inl h.2)
  exact .inr (.inr h.1)

lemma block_core (v : (X,B) ∈ blocks Z g) : core ⊆ B := by
  rcases block_kind v with rfl|rfl|rfl|rfl|rfl <;> decide

lemma block_joined (v : (X,B) ∈ blocks Z g) : Joined B := by
  rcases block_kind v with rfl|rfl|rfl|rfl|rfl <;> unfold LocalWeights.Joined <;> decide +kernel

lemma Layout.sub (r : Layout Z g k) (v : (X,B) ∈ blocks Z g) : X ⊆ Z := by
  rcases mem_blocks.mp v with ⟨h,_⟩|⟨h,_⟩|⟨b,x⟩
  · rw [h]
    exact empty_subset _
  · rw [h]
  exact (r.valid _ b).fit _ x

lemma Layout.zero (r : Layout Z g k) (v : (∅,B) ∈ blocks Z g) : B = core := by
  rcases mem_blocks.mp v with h|h|h
  · exact h.2
  · exact (r.ne h.1.symm).elim
  exact ((r.valid _ h.1).lower h.2).elim

lemma Layout.top (r : Layout Z g k) (v : (Z,B) ∈ blocks Z g) : B = cube := by
  rcases mem_blocks.mp v with h|h|h
  · exact (r.ne h.1).elim
  · exact h.2
  exact ((r.valid _ h.1).upper h.2).elim

lemma Layout.mono (r : Layout Z g k) (v : (X,B) ∈ blocks Z g)
    (w : (Y,L) ∈ blocks Z g) (d : X ⊆ Y) : B ⊆ L := by
  rcases mem_blocks.mp v with ⟨_,rfl⟩|⟨rfl,rfl⟩|⟨b,x⟩
  · exact block_core w
  · have t := Subset.antisymm d (r.sub w)
    subst Y
    rw [r.top w]
  rcases mem_blocks.mp w with ⟨rfl,_⟩|⟨_,rfl⟩|⟨l,y⟩
  · exact ((r.valid _ b).lower ((subset_empty.mp d) ▸ x)).elim
  · exact fun T _ => in_cube T
  by_cases a : B = L
  · rw [a]
  have h := r.meet B L b l a X x Y y
  rw [union_eq_right.mpr d] at h
  exact ((r.valid _ l).upper (h ▸ y)).elim

lemma Layout.unique (r : Layout Z g k) (v : (X,B) ∈ blocks Z g)
    (w : (X,L) ∈ blocks Z g) : B = L :=
  Subset.antisymm (r.mono v w Subset.rfl) (r.mono w v Subset.rfl)


end Frankl.TwoTriples
