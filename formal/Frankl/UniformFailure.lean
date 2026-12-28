module

public import Frankl.EnoughChoices
public import Frankl.SixBlocks

/-!
# Failure of the Morris implication for every uniformity at least four
-/

@[expose] public section
namespace Frankl.Restricted
open Finset LocalWeights StopEvents Classes SingleFace

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma completion_cover (v : P.biUnion id = V) (b : P.Nonempty)
    {s : ℕ} (hs : 0 < s) (hw : s ≤ #W) :
    (box P (powersetCard s W)).biUnion id = V ∪ W := by
  have p : P ⊆ V.powerset := fun X x =>
    mem_powerset.mpr fun j t => v ▸ mem_biUnion.mpr ⟨X,x,t⟩
  ext j
  constructor
  · intro u
    obtain ⟨X,x,t⟩ := mem_biUnion.mp u
    exact mem_powerset.mp (box_fit p paddings x) t
  intro u
  rcases mem_union.mp u with jv|jw
  · rw [← v] at jv
    obtain ⟨X,x,r⟩ := mem_biUnion.mp jv
    obtain ⟨Y,y⟩ := powersetCard_nonempty.mpr hw
    exact mem_biUnion.mpr ⟨_,box_intro x y,mem_union_left _ r⟩
  obtain ⟨X,x⟩ := b
  obtain ⟨Y,y,t,m⟩ := exists_subsuperset_card_eq
    (singleton_subset_iff.mpr jw) (by rw [card_singleton]; omega : #({j} : Finset α) ≤ s) hw
  exact mem_biUnion.mpr ⟨_,box_intro x (mem_powersetCard.mpr ⟨t,m⟩),
    mem_union_right _ (singleton_subset_iff.mp y)⟩

lemma completion_size {k s : ℕ} (d : Disjoint V W) (p : P ⊆ V.powerset)
    (u : ∀ X ∈ P, #X = k) :
    ∀ X ∈ box P (powersetCard s W), #X = k+s := by
  intro Z z
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim z
  obtain ⟨t,m⟩ := mem_powersetCard.mp y
  rw [card_union_of_disjoint (d.mono (mem_powerset.mp (p x)) t),u _ x,m]

lemma blocks_fit : blocks ⊆ seven.powerset := by decide +kernel

lemma add_marks (s : ℕ) {R : Finset ℕ} (m : #R = 3*s+25) (o : ∀ i ∈ R, 8 ≤ i) :
    Pass (seven ∪ R) (box blocks (powersetCard s R)) ∧
    ¬FC (seven ∪ R) (box blocks (powersetCard s R)) := by
  have d : Disjoint seven R := by
    refine disjoint_left.mpr fun i a b => ?_
    exact ((show ∀ i ∈ seven, i < 8 by decide) i a).not_ge (o _ b)
  have z : ∀ j ∈ R, witness j = 0 := by
    intro j hj
    have l := o j hj
    unfold witness
    split <;> omega
  refine ⟨⟨witness,?_,?_⟩,fun c => failed (hitting d ⟨1,by decide⟩ blocks_fit
    (by decide) (fun Z h => ?_) c)⟩
  · rw [sum_union d]
    exact lt_of_lt_of_le (by decide : 0 < ∑ j ∈ seven, witness j) (Nat.le_add_right _ _)
  · intro i hi
    rcases mem_union.mp hi with a|b
    · rw [margin a d blocks_fit s z]
      have t := (positive_table i a).2
      rw [show (2:ℤ)^(#seven-1) = 64 by decide,mul_comm (witness i:ℤ)]
      exact keep_sign (positive_table i a).1.le t (plentiful s m)
    exact zero_point (box_fit blocks_fit paddings) hi (z i b)
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim h
  exact box_intro x (paddings y)

/-- The six quadruples need just seven points. The other ranks here
use 3k+20 labels, with no extra assumptions on the union closure. -/
theorem failure_every_uniformity (k : ℕ) (hk : 4 ≤ k) :
    ∃ (V : Finset ℕ) (P : CubeFamily ℕ), #V ≤ 3*k+20 ∧ P.biUnion id = V ∧
      (∀ X ∈ P, #X = k) ∧ Pass V P ∧ ¬ FC V P := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  by_cases g : s = 0
  · subst s
    exact ⟨seven,blocks,by decide,four.2.2.1,four.1,passes,failed⟩
  let R := Ico 8 (8+(3*s+25))
  have m : #R = 3*s+25 := by simp [R]
  have o : ∀ i ∈ R, 8 ≤ i := fun _ hi => (mem_Ico.mp hi).1
  have d : Disjoint seven R := disjoint_left.mpr fun i a b =>
    ((show ∀ i ∈ seven, i < 8 by decide) i a).not_ge (o _ b)
  exact ⟨seven ∪ R,box blocks (powersetCard s R),
    by rw [card_union_of_disjoint d,four.2.2.2,m]; omega,
    completion_cover four.2.2.1 ⟨{1,2,4,5},by decide⟩ (Nat.pos_of_ne_zero g) (by omega),
    completion_size d blocks_fit four.1,add_marks s m o⟩

end Frankl.Restricted
