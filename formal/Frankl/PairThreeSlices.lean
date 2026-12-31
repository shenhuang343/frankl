module

public import Frankl.PairThreeNarrow

/-!
# The sections determined by a fixed pattern
-/

@[expose] public section
namespace Frankl.PairThree
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

def part (U : Finset α) (X : Finset α) (D : CubeFamily α) : CubeFamily α :=
  U.powerset.filter fun Y => X ∪ Y ∈ D

lemma part_mem : Y ∈ part U X D ↔ Y ⊆ U ∧ X ∪ Y ∈ D := by
  rw [part,mem_filter,mem_powerset]

lemma part_fit (U X : Finset α) (D : CubeFamily α) : part U X D ⊆ U.powerset :=
  filter_subset ..

lemma part_none (d : D ⊆ U.powerset) : part U ∅ D = D := by
  ext Y
  rw [part_mem,empty_union]
  exact ⟨And.right,fun g => ⟨mem_powerset.mp (d g),g⟩⟩

lemma part_cut (u : U ⊆ V) (d : Cut V D) (X : Finset α) : Cut U (part U X D) := by
  refine ⟨part_fit ..,?_⟩
  intro Y y i hi
  obtain ⟨l,h⟩ := part_mem.mp y
  refine part_mem.mpr ⟨insert_subset hi l,?_⟩
  rw [union_insert]
  exact d.rises _ h _ (u hi)

lemma part_mono (U X : Finset α) (a : A ⊆ B) : part U X A ⊆ part U X B :=
  fun _ x => part_mem.mpr ⟨(part_mem.mp x).1,a (part_mem.mp x).2⟩

lemma part_grow (u : U ⊆ V) (d : Cut V D) (a : X ⊆ Y) (b : Y ⊆ V) :
    part U X D ⊆ part U Y D := by
  intro Z z
  obtain ⟨l,h⟩ := part_mem.mp z
  exact part_mem.mpr ⟨l,SingleFace.upward d.rises h (union_subset_union a Subset.rfl)
    (union_subset b (l.trans u))⟩

lemma part_low (a : X ⊆ S) (U : Finset α) (D : CubeFamily α) :
    part U X (face₀ (S ∪ U) D) = part U X D := by
  ext Y
  rw [part_mem,part_mem,mem_face₀]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,union_subset_union a h.1,h.2⟩⟩

lemma part_high (a : X ⊆ S) (U : Finset α) (i : α) (D : CubeFamily α) :
    part U X (face₁ i (S ∪ U) D) = part U (insert i X) D := by
  ext Y
  rw [part_mem,part_mem,mem_face₁,insert_union]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,union_subset_union a h.1,h.2⟩⟩


end Frankl.PairThree
