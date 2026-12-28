module

public import Frankl.ShadowEntry

/-!
# Choosing a shadow that controls all remaining directions
-/

@[expose] public section
namespace Frankl.MinimumShadow
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability SixTail StoppedFibre

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma erased_mem {P : CubeFamily α} (x : X ∈ P ∩ S.powerset) (i : α) :
    X.erase i ∈ P ∩ (S.erase i).powerset ∪ face₁ i (S.erase i) P := by
  obtain ⟨a,b⟩ := mem_inter.mp x
  have d := erase_subset_erase i (mem_powerset.mp b)
  by_cases e : i ∈ X
  · exact mem_union_right _ (mem_face₁.mpr ⟨d,by rwa [insert_erase e]⟩)
  exact mem_union_left _ (mem_inter.mpr ⟨by rwa [erase_eq_of_notMem e],mem_powerset.mpr d⟩)

theorem projected (P : CubeFamily α) (jv : j ∈ S.erase i) :
    #(upper (P ∩ S.powerset) S j) ≤
      2*#(upper (P ∩ (S.erase i).powerset ∪ face₁ i (S.erase i) P) (S.erase i) j) := by
  let D := upper (P ∩ (S.erase i).powerset ∪ face₁ i (S.erase i) P) (S.erase i) j
  have a : upper (P ∩ S.powerset) S j ⊆ D ∪ D.image (insert i) := by
    intro X x
    obtain ⟨d,Y,y,m,t⟩ := mem_filter.mp x
    have u : X.erase i ∈ D := mem_filter.mpr
      ⟨mem_powerset.mpr (erase_subset_erase i (mem_powerset.mp d)),Y.erase i,
        erased_mem y i,mem_erase.mpr ⟨ne_of_mem_erase jv,m⟩,erase_subset_erase i t⟩
    by_cases e : i ∈ X
    · exact mem_union_right _ (mem_image.mpr ⟨_,u,insert_erase e⟩)
    rw [erase_eq_of_notMem e] at u
    exact mem_union_left _ u
  rw [two_mul]
  exact (card_le_card a).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))

lemma double_avoid (A B : CubeFamily α) (jv : j ∈ V) :
    2*#(upper (A ∪ B) V j)+2*#(avoid V A B j) ≤ 2^#V := by
  have b := StopEvents.opposite V (A ∪ B) ∅ j
  have eq : avoid V (A ∪ B) ∅ j = avoid V A B j := by
    ext Y
    simp only [avoid,mem_filter,union_empty]
  rw [eq] at b
  have e := card_sdiff_add_card_eq_card
    (show avoid V A B j ⊆ (V.erase j).powerset from filter_subset ..)
  rw [card_powerset] at e
  rw [← card_erase_add_one jv,pow_succ]
  omega

theorem minimum (r : Reduces P) (s : V.Nonempty) :
    ∃ i ∈ V, 3*#(cone (V.erase i) (face₁ i (V.erase i) P)) < 2^#(V.erase i) ∧
      Controls (V.erase i) (P ∩ (V.erase i).powerset) (face₁ i (V.erase i) P) := by
  obtain ⟨i,u,m⟩ := exists_min_image V (fun j => #(upper (P ∩ V.powerset) V j)) s
  have b := cone_upper P (notMem_erase i V)
  rw [insert_erase u] at b
  refine ⟨i,u,?_,?_⟩
  · have t := r V s
    unfold Stops at t
    push Not at t
    obtain ⟨j,w,l⟩ := t
    have k := m _ w
    have g : 2^#V = 2^#(V.erase i)*2 := by rw [← pow_succ,card_erase_add_one u]
    omega
  intro j hj
  have q := m j (mem_of_mem_erase hj)
  have f := projected P hj
  have a := double_avoid (P ∩ (V.erase i).powerset) (face₁ i (V.erase i) P) hj
  omega


end Frankl.MinimumShadow
