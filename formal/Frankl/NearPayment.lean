module

public import Frankl.NearPack

/-!
# Five distinct full sections on a six-column exterior
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

lemma join_full (c : Joined H) (x : part e H X = cube) (y : part e H Y = cube) :
    part e H (X ∪ Y) = cube := by
  refine Subset.antisymm (fun T _ => in_cube T) fun T t => ?_
  have a : T ∈ part e H X := by rwa [x]
  have b : T ∈ part e H Y := by rwa [y]
  simpa only [union_self] using part_join c a b

lemma Small.all_full (r : Small e H 1 Z) : part e H (outside e H) = cube := by
  have z := r.four
  obtain ⟨i,a,j,b,d⟩ := one_lt_card.mp (show 1 < #(occupied e H Z) by omega)
  have h := join_full r.closed (r.full a).2 (r.full b).2
  have v : (outside e H \ {i}) ∪ (outside e H \ {j}) = outside e H := by
    ext l
    simp only [mem_union,mem_sdiff,mem_singleton]
    by_cases x : l = i
    · subst l
      tauto
    tauto
  rwa [v] at h

def paid (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :=
  (occupied e H Z).image fun i => outside e H \ {i}

lemma Small.paid_size (r : Small e H 1 Z) : 4 ≤ #(paid e H Z) := by
  refine r.four.trans_eq (card_image_of_injOn ?_).symm
  intro i a j b v
  have x : ({i} : Finset α) ⊆ outside e H := singleton_subset_iff.mpr (r.full a).1
  have y : ({j} : Finset α) ⊆ outside e H := singleton_subset_iff.mpr (r.full b).1
  have h := congrArg (fun T => outside e H \ T) v
  simpa only [Finset.sdiff_sdiff_eq_self x,Finset.sdiff_sdiff_eq_self y,singleton_inj] using h

lemma Small.paid_sub (r : Small e H 1 Z) : paid e H Z ⊆ others e H (outside e H) := by
  intro X x
  obtain ⟨i,u,rfl⟩ := mem_image.mp x
  obtain ⟨h,v⟩ := r.full u
  refine mem_others.mpr ⟨?_,cube_nonempty r.base v,cube_active v⟩
  intro d
  have a : i ∈ outside e H \ {i} := d.symm ▸ h
  exact (mem_sdiff.mp a).2 (mem_singleton_self _)

theorem Small.minimum (r : Small e H 1 Z) : 201 ≤ #H := by
  have y : Problem e H 1 (outside e H) := ⟨r.closed,r.base,r.limit,r.all_full⟩
  have t : (∑ X ∈ paid e H Z, cost (part e H X)) ≤ subtotal e H (outside e H) cost :=
    sum_le_sum_of_subset_of_nonneg r.paid_sub
      (fun X _ _ => (cost_classification (r.stable X)).1)
  have j (X) (x : X ∈ paid e H Z) : cost (part e H X) = 16 := by
    obtain ⟨_,a,rfl⟩ := mem_image.mp x
    rw [(r.full a).2,all_rows.2.2.2]
  rw [sum_congr rfl j,sum_const,nsmul_eq_mul] at t
  have d := y.upper
  have l := r.paid_size
  omega


end Frankl.NearOverlap
