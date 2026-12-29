module

public import Frankl.ExactExtension

/-!
# Characterizing strict majority with a prescribed internal family
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {L : Finset α}

lemma covered_balance (p : P ⊆ V.powerset) (c : Joined P) (d : Deletable P)
    (z : leftOver V P = ∅) : Pattern V P P := by
  have h : V ⊆ covered P := sdiff_eq_empty_iff_subset.mp z
  refine ⟨c,inter_eq_left.mpr p,fun i hi => ?_,by simp [z]⟩
  obtain ⟨j,_,m⟩ := d.choose_mate hi
  have v : P.filter (i ∈ ·) = P.filter (j ∈ ·) := by
    ext X
    rw [mem_filter,mem_filter]
    exact ⟨fun w => ⟨w.1,m.implication d w.1 ((mem_powerset.mp (p w.1)).trans h) w.2⟩,
      fun w => ⟨w.1,m.symm.implication d w.1 ((mem_powerset.mp (p w.1)).trans h) w.2⟩⟩
  have a := pair_total c d m.1
  unfold occurs at a
  rw [← v,← two_mul] at a
  exact a

lemma bit_bound (p : P ⊆ V.powerset) (z : (leftOver V P).Nonempty) :
    bits V P + (#V+1) ≤ (#V)^2+3 := by
  have e : #(leftOver V P) + #(covered P) = #V := card_sdiff_add_card_eq_card (covered_sub p)
  obtain ⟨u,w⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr z).ne'
  unfold bits
  rw [← e,w,Nat.succ_sub_one]
  have b : #(covered P) ≤ #(covered P)^2 := by
    rcases Nat.eq_zero_or_pos #(covered P) with a|a
    · simp [a]
    simpa only [one_mul,pow_two] using Nat.mul_le_mul_right #(covered P) (show 1 ≤ #(covered P) from a)
  nlinarith only [b,Nat.zero_le (u * #(covered P))]

def Criterion (V : Finset α) (P : CubeFamily α) : Prop :=
  Deletable P ∧ ¬Certificate (leftOver V P) (P ∩ (leftOver V P).powerset)

theorem necessary (c : Joined H) (u : H ∩ V.powerset = P) (r : AtMostHalf V H) :
    Criterion V P := by
  subst P
  exact ⟨necessary_delete c r,necessary_rest c r rfl⟩

theorem bounded_pattern (p : P ⊆ V.powerset) (c : Joined P) (a : Criterion V P)
    (v : V ⊆ L) (n : #V + ((#V)^2+3) ≤ #L) :
    ∃ F ⊆ L.powerset, Pattern V P F := by
  rcases (leftOver V P).eq_empty_or_nonempty with z|z
  · exact ⟨P,p.trans (powerset_mono.mpr v),covered_balance p c a.1 z⟩
  exact realize_on p c a.1 a.2 v ((Nat.add_le_add_left (bit_bound p z) _).trans n)
    (by decide : 0 < 1) (by simp)

/-- Every such extension can be replaced by one in which all uncovered
columns are strictly below half. The ambient set need only have n²+3 extra points. -/
theorem fixed_iff (p : P ⊆ V.powerset) (c : Joined P) (v : V ⊆ L)
    (n : #V + ((#V)^2+3) ≤ #L) :
    (∃ F ⊆ L.powerset, Pattern V P F) ↔ Criterion V P := by
  refine ⟨?_,fun a => bounded_pattern p c a v n⟩
  rintro ⟨_,_,w⟩
  exact necessary w.1 w.2.1 w.half

theorem exact_iff [Infinite α] (p : P ⊆ V.powerset) (c : Joined P) :
    (∃ H, Joined H ∧ H ∩ V.powerset = P ∧ AtMostHalf V H) ↔ Criterion V P := by
  constructor
  · rintro ⟨_,h,e,r⟩
    exact necessary h e r
  intro a
  obtain ⟨L,v,u⟩ := Infinite.exists_superset_card_eq V (#V + ((#V)^2+3)) (by omega)
  obtain ⟨F,_,z⟩ := bounded_pattern p c a v u.ge
  exact ⟨F,z.1,z.2.1,z.half⟩

theorem strict_iff [Infinite α] (p : P ⊆ V.powerset) (c : Joined P) :
    (∀ H, Joined H → H ∩ V.powerset = P → ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·))) ↔
      (¬Deletable P ∨ FC (leftOver V P) (P ∩ (leftOver V P).powerset)) := by
  have z : Certificate (leftOver V P) (P ∩ (leftOver V P).powerset) ↔
      FC (leftOver V P) (P ∩ (leftOver V P).powerset) := by
    refine ⟨certificate_suffices inter_subset_right,fun f => ?_⟩
    obtain ⟨i,hi,_⟩ := f P c inter_subset_left
    exact (iff_certificate inter_subset_right ⟨i,hi⟩).mp f
  have w := not_congr (exact_iff p c)
  unfold Criterion AtMostHalf at w
  rw [z] at w
  push Not at w
  tauto

end Frankl.AtomFC
