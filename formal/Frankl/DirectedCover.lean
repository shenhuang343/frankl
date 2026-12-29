module

public import Frankl.DirectedSites

/-!
# Reaching at least a + 1 new predecessors per added site
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {M N : α → α → ℝ} {y : α → ℝ} {D q R : ℝ} {a s t : ℕ}


noncomputable def missedSites (V : Finset α) (M : α → α → ℝ) (Z : Finset α) (a : ℕ) :=
  V.filter (fun i => ∀ j ∈ sites V M i a, j ∉ Z)

lemma missed_iff : i ∈ missedSites V M Z a ↔ i ∈ V ∧ ∀ j ∈ sites V M i a, j ∉ Z := by
  exact mem_filter

lemma many_predecessors {T : α → Finset α} (v : S.Nonempty)
    (b : ∀ i ∈ S, T i ⊆ S) (h : ∀ i ∈ S, a < #(T i)) :
    ∃ j ∈ S, a < #(S.filter fun i => j ∈ T i) := by
  by_contra! q
  have u := sum_le_sum q
  have z := sum_lt_sum_of_nonempty v h
  have t : (∑ j ∈ S, #(S.filter fun i => j ∈ T i)) = ∑ i ∈ S, #(T i) := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i m => ?_
    rw [←card_filter,filter_mem_eq_inter,inter_eq_right.mpr (b i m)]
  exact z.not_ge (t ▸ u)


theorem few_uncovered (V : Finset α) (M : α → α → ℝ) (a : ℕ) :
    ∃ S ⊆ V, (a+1) * #S ≤ #V ∧
      ∀ j ∈ V, #((missedSites V M S a).filter fun i => j ∈ sites V M i a) ≤ a := by
  let H := fun S => missedSites V M S a
  let B := V.powerset.filter (fun S => #(H S)+(a+1)*#S ≤ #V)
  have e : B.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset V),?_⟩⟩
    rw [card_empty,mul_zero,add_zero]
    exact card_le_card (fun _ x => (missed_iff.mp x).1)
  obtain ⟨S,h,b⟩ := exists_max_image B card e
  obtain ⟨w,z⟩ := mem_filter.mp h
  have d := mem_powerset.mp w
  refine ⟨S,d,(Nat.le_add_left ..).trans z,fun j m => ?_⟩
  change #((H S).filter fun i => j ∈ sites V M i a) ≤ a
  by_contra! t
  have jn : j ∉ S := by
    obtain ⟨k,l⟩ := card_pos.mp (Nat.zero_le a |>.trans_lt t)
    obtain ⟨u,r⟩ := mem_filter.mp l
    exact (missed_iff.mp u).2 j r
  have y : H (insert j S) ⊆ (H S).filter (fun i => j ∉ sites V M i a) := by
    intro k c
    obtain ⟨v,w⟩ := missed_iff.mp c
    refine mem_filter.mpr ⟨missed_iff.mpr ⟨v,fun l r x => w l r (mem_insert_of_mem x)⟩,?_⟩
    exact fun r => w j r (mem_insert_self ..)
  have g := card_le_card y
  have e := card_filter_add_card_filter_not (s:=H S) (fun i => j ∈ sites V M i a)
  have v : insert j S ∈ B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset m d),?_⟩
    rw [card_insert_of_notMem jn,Nat.mul_add,Nat.mul_one]
    omega
  have f := b _ v
  rw [card_insert_of_notMem jn] at f
  omega

end Frankl.FiniteThreshold
