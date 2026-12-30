module

public import Frankl.OverlapSums

/-!
# Why the constant term contains a whole four-cube
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

def Deficit (e : Fin 4 ↪ α) (H : CubeFamily α) (k : ℕ) : Prop :=
  ∀ t, bias H (e t) ≤ -(k:ℤ)

lemma deficits (u : Deficit e H k) :
    amount e H centre ≤ -(k:ℤ) ∧ amount e H total ≤ -2*(k:ℤ) := by
  have a := centre_sum e H
  have b := total_sum e H
  have v := u 0
  have w := u 1
  have x := u 2
  have y := u 3
  omega

lemma exact_in (a : part e H ∅ = core) : rename e core ⊆ H :=
  ((exact_part.mp a).symm.subset.trans inter_subset_left)

lemma negative_part (a : part e H ∅ = core) {f : Cells → ℤ}
    (p : 0 < f core) (g : amount e H f ≤ 0) : ∃ Z ∈ tags e H, f (part e H Z) < 0 := by
  by_contra! h
  have d := (single_le_sum h (active_base (exact_in a))).trans g
  rw [a] at d
  exact p.not_ge d

lemma whole_part (c : Joined H) (s : rename e core ⊆ H)
    (x : centre (part e H X) < 0) (y : total (part e H Y) < 0) :
    part e H (X ∪ Y) = cube := by
  refine Subset.antisymm (fun T _ => in_cube T) ?_
  intro T _
  obtain ⟨D,d,R,r,rfl⟩ := both_signs (part_stable c s X) (part_stable c s Y) x y T
  exact part_join c d r

lemma cube_active (p : part e H Z = cube) : Z ∈ tags e H :=
  active_part.mpr (p.symm ▸ (show cube.Nonempty from ⟨∅,in_cube _⟩))

lemma cube_nonempty (a : part e H ∅ = core) (p : part e H Z = cube) : Z ≠ ∅ := by
  rintro rfl
  rw [a] at p
  exact (show core ≠ cube by decide) p

theorem forced_cube (c : Joined H) (a : part e H ∅ = core) (u : Deficit e H k) :
    ∃ Z ∈ tags e H, Z ≠ ∅ ∧ part e H Z = cube := by
  obtain ⟨g,h⟩ := deficits u
  obtain ⟨X,_,x⟩ := negative_part a (f:=centre) (by decide) (by omega)
  obtain ⟨Y,_,y⟩ := negative_part a (f:=total) (by decide) (by omega)
  have v := whole_part c (exact_in a) x y
  exact ⟨_,cube_active v,cube_nonempty a v,v⟩


end Frankl.TwoTriples
