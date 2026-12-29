module

public import Frankl.DenseEquality

/-!
# Internal size gap and strict majority for marked columns
-/

@[expose] public section
namespace Frankl.EqualFaces
open Finset LocalWeights StopEvents Classes SingleFace DenseFC SharpFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma remainder_inclusion (V : Finset α) (H : CubeFamily α) : rest V H ⊆ V := sdiff_subset

lemma partition_size (V : Finset α) (H : CubeFamily α) : #(rest V H)+#(free V H) = #V :=
  card_sdiff_add_card_eq_card (free_sub V H)

lemma sparse_internal (n : 2 ≤ #V) (d : Dense V H) (c : Joined H) (r : AtMostHalf V H)
    (u : #(rest V H) ≤ 1) : H ∩ V.powerset = (free V H).powerset := by
  ext X
  rw [mem_inter,mem_powerset,mem_powerset]
  constructor
  · rintro ⟨x,s⟩
    exact ((internal_iff n d c r s).mp x).resolve_right (fun b => by omega)
  intro y
  have s := y.trans (free_sub V H)
  exact ⟨(internal_iff n d c r s).mpr (Or.inl y),s⟩

lemma twin_count (n : 2 ≤ #V) (d : Dense V H) (c : Joined H) (r : AtMostHalf V H)
    (u : #(rest V H) = 2) : #(H ∩ V.powerset) = 2*2^#(free V H) := by
  let A := (free V H).powerset
  let f := fun X => X ∪ rest V H
  have sub (X) (x : X ∈ A) : X ⊆ V := (mem_powerset.mp x).trans (free_sub V H)
  have eq : H ∩ V.powerset = A ∪ A.image f := by
    ext X
    rw [mem_inter,mem_powerset,mem_union]
    constructor
    · rintro ⟨x,s⟩
      rcases (internal_iff n d c r s).mp x with t|⟨_,t⟩
      · exact Or.inl (mem_powerset.mpr t)
      refine Or.inr (mem_image.mpr ⟨X ∩ free V H,mem_powerset.mpr inter_subset_right,?_⟩)
      have b : X \ free V H = rest V H :=
        Subset.antisymm (sdiff_subset_sdiff s Subset.rfl)
          (fun i hi => mem_sdiff.mpr ⟨t hi,(mem_sdiff.mp hi).2⟩)
      rw [show f (X ∩ free V H) = (X ∩ free V H) ∪ rest V H by rfl,union_comm,← b,
        sdiff_union_inter]
    rintro (x|x)
    · exact ⟨(internal_iff n d c r (sub X x)).mpr (Or.inl (mem_powerset.mp x)),sub X x⟩
    obtain ⟨Y,y,rfl⟩ := mem_image.mp x
    have h : f Y ⊆ V := union_subset (sub Y y) (remainder_inclusion V H)
    exact ⟨(internal_iff n d c r h).mpr (Or.inr ⟨u,subset_union_right⟩),h⟩
  have clear (X) (x : X ∈ A) : f X ∩ free V H = X := by
    have t := mem_powerset.mp x
    ext i
    simp only [f,rest,mem_inter,mem_union,mem_sdiff]
    grind
  have inj : Set.InjOn f ↑A := fun X x Y y h =>
    (clear X x).symm.trans ((congrArg (· ∩ free V H) h).trans (clear Y y))
  have dis : Disjoint A (A.image f) := by
    apply disjoint_left.mpr
    intro X x m
    obtain ⟨Y,_,rfl⟩ := mem_image.mp m
    obtain ⟨i,v⟩ := card_pos.mp (show 0 < #(rest V H) by omega)
    exact (mem_sdiff.mp v).2 (mem_powerset.mp x (mem_union_right _ v))
  rw [eq,card_union_of_disjoint dis,card_image_of_injOn inj,two_mul]
  simp [A]

theorem sizes (n : 2 ≤ #V) (d : Dense V H) (c : Joined H) (r : AtMostHalf V H) :
    #(H ∩ V.powerset) = 2^#V ∨ 2*#(H ∩ V.powerset) = 2^#V := by
  have k := partition_size V H
  rw [← k,pow_add]
  rcases restricted_size n d c r with u|v
  · rw [sparse_internal n d c r u,card_powerset]
    rcases (show #(rest V H) = 0 ∨ #(rest V H) = 1 by omega) with a|a <;> simp [a]
  right
  rw [twin_count n d c r v.1,v.1]
  ring

theorem strict_gap (n : 2 ≤ #V) (d : 5*2^#V ≤ 18*#(H ∩ V.powerset))
    (u : 2*#(H ∩ V.powerset) < 2^#V) (c : Joined H) :
    ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  by_contra! t
  rcases sizes n d c t with e|e <;> omega


/-- Coverage and separation of the prescribed internal columns suffice
to rule out both exceptional cases. -/
theorem all_free (n : 2 ≤ #V) (u : 5*2^#V ≤ 18*#(P ∩ V.powerset))
    (cover : ∀ i ∈ V, ∃ X ∈ P ∩ V.powerset, i ∈ X)
    (dist : ∀ i ∈ V, ∀ j ∈ V.erase i, ∃ X ∈ P ∩ V.powerset, ¬(i ∈ X ↔ j ∈ X))
    (s : P ⊆ H) (c : Joined H) (r : AtMostHalf V H) :
    free V H = V := by
  have b : P ∩ V.powerset ⊆ H ∩ V.powerset :=
    subset_inter (inter_subset_left.trans s) inter_subset_right
  have d : Dense V H := u.trans (Nat.mul_le_mul_left _ (card_le_card b))
  refine Subset.antisymm (free_sub V H) ?_
  intro i hi
  by_contra w
  obtain ⟨X,x,y⟩ := cover i hi
  have aux (Y) (h : Y ∈ P ∩ V.powerset) :=
    (internal_iff n d c r (mem_powerset.mp (mem_inter.mp h).2)).mp (mem_inter.mp (b h)).1
  have a := (aux X x).resolve_left (fun g => w (g y))
  obtain ⟨l,j,diff,eq⟩ := card_eq_two.mp a.1
  have p : ({l,j} : Finset α) ⊆ V := eq ▸ remainder_inclusion V H
  obtain ⟨hl,hj⟩ := insert_subset_iff.mp p
  obtain ⟨Y,h,k⟩ := dist l hl j (mem_erase.mpr ⟨diff.symm,singleton_subset_iff.mp hj⟩)
  apply k
  have m : l ∈ rest V H := by rw [eq];simp
  have o : j ∈ rest V H := by rw [eq];simp
  rcases aux Y h with e|e
  · exact iff_of_false (fun a => (mem_sdiff.mp m).2 (e a)) (fun a => (mem_sdiff.mp o).2 (e a))
  exact iff_of_true (e.2 m) (e.2 o)

theorem product (n : 2 ≤ #V) (u : 5*2^#V ≤ 18*#(P ∩ V.powerset))
    (cover : ∀ i ∈ V, ∃ X ∈ P ∩ V.powerset, i ∈ X)
    (dist : ∀ i ∈ V, ∀ j ∈ V.erase i, ∃ X ∈ P ∩ V.powerset, ¬(i ∈ X ↔ j ∈ X))
    (s : P ⊆ H) (c : Joined H) (r : AtMostHalf V H)
    (x : X ∈ H) (y : Y ⊆ V) : (X \ V) ∪ Y ∈ H := by
  have e := all_free n u cover dist s c r
  have w := free_product c r x (show Y ⊆ free V H by rwa [e])
  rwa [e] at w

end Frankl.EqualFaces
