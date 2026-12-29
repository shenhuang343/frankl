module

public import Frankl.BalancedCore

/-!
# Removal of a balanced pair preserves internal density
-/

@[expose] public section
namespace Frankl.EqualFaces
open Finset LocalWeights StopEvents Classes SingleFace DenseFC SharpFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Both-missing rows map bijectively to both-present rows. -/
theorem retract_pair (c : Joined H) (r : AtMostHalf V H) (hi : i ∈ V) (hj : j ∈ V)
    (a : ({i,j} : Finset α) ∈ H) (x : X ∈ H) : X \ {i,j} ∈ H := by
  let B := ({i,j} : Finset α)
  let L := H \ (col H i ∪ col H j)
  let R := col H i ∩ col H j
  have sub : col H i ∪ col H j ⊆ H := union_subset (filter_subset ..) (filter_subset ..)
  have count : #R ≤ #L := by
    have g := card_union_add_card_inter (col H i) (col H j)
    have t := card_sdiff_add_card_eq_card sub
    have u : 2*#(col H i) ≤ #H := r i hi
    have v : 2*#(col H j) ≤ #H := r j hj
    unfold R L
    omega
  have eq (Y) (y : Y ∈ L) : (Y ∪ B) \ B = Y := by
    have e := mem_sdiff.mp y
    have u : i ∉ Y := fun m => e.2 (mem_union_left _ (mem_filter.mpr ⟨e.1,m⟩))
    have v : j ∉ Y := fun m => e.2 (mem_union_right _ (mem_filter.mpr ⟨e.1,m⟩))
    ext b
    simp only [B,mem_sdiff,mem_union,mem_insert,mem_singleton]
    grind
  have inc : L.image (· ∪ B) ⊆ R := by
    intro Y y
    obtain ⟨Z,z,rfl⟩ := mem_image.mp y
    have g := c _ (mem_sdiff.mp z).1 _ a
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨g,mem_union_right _ (mem_insert_self ..)⟩,
      mem_filter.mpr ⟨g,mem_union_right _ (mem_insert_of_mem (mem_singleton_self j))⟩⟩
  have t : #(L.image (· ∪ B)) = #L := by
    refine card_image_of_injOn ?_
    intro R₁ y R₂ z b
    exact (eq _ y).symm.trans ((congrArg (· \ B) b).trans (eq _ z))
  have z : X ∪ B ∈ R := by
    have g := c _ x _ a
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨g,mem_union_right _ (mem_insert_self ..)⟩,
      mem_filter.mpr ⟨g,mem_union_right _ (mem_insert_of_mem (mem_singleton_self j))⟩⟩
  rw [← eq_of_subset_of_card_le inc (by omega)] at z
  obtain ⟨Y,y,w⟩ := mem_image.mp z
  have b : X \ B = Y := by
    calc
      _ = (X ∪ B) \ B := by ext l; simp
      _ = _ := by rw [← w,eq Y y]
  exact b.symm ▸ (mem_sdiff.mp y).1


lemma split_bound (f : ∀ X ∈ H, X \ U ∈ H) (g : ∀ X ∈ H, X ⊆ V → X ∩ U ∈ P) :
    #(H ∩ V.powerset) ≤ #(H ∩ (V \ U).powerset)*#P := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun X => (X \ U,X ∩ U)) ?_ ?_
  · intro X x
    obtain ⟨t,v⟩ := mem_inter.mp x
    have y := mem_powerset.mp v
    exact mem_product.mpr ⟨mem_inter.mpr ⟨f X t,mem_powerset.mpr
      (sdiff_subset_sdiff y Subset.rfl)⟩,g X t y⟩
  intro X _ Y _ b
  obtain ⟨e,k⟩ := Prod.mk.inj b
  exact (sdiff_union_inter X U).symm.trans (by rw [e,k,sdiff_union_inter])

lemma Dense.drop (d : Dense V H) (u : U ⊆ V) (f : ∀ X ∈ H, X \ U ∈ H) :
    Dense (V \ U) H := by
  have a := split_bound (P:=U.powerset) (V:=V) f
    (fun _ _ _ => mem_powerset.mpr inter_subset_right)
  rw [card_powerset] at a
  unfold Dense at *
  rw [← card_sdiff_add_card_eq_card u,pow_add] at d
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^#U by positivity)
  rw [mul_assoc,mul_assoc]
  exact d.trans (Nat.mul_le_mul_left _ a)

lemma erase_finset (c : Joined H) (r : AtMostHalf V H) (u : U ⊆ V)
    (a : ∀ i ∈ U, ({i} : Finset α) ∈ H) (X) (x : X ∈ H) : X \ U ∈ H :=
  (independent c (r.mono u) a x Subset.rfl).1

end Frankl.EqualFaces
