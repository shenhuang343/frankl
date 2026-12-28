module

public import Frankl.SlotTotals
public import Frankl.Vaughan

/-!
# The size and score of a hitting event on disjoint equal blocks
-/

@[expose] public section
namespace Frankl.SparseFailure
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r : ℕ} {q : α → ℝ}

noncomputable def den (r : ℕ) := (2:ℝ)^r-1
noncomputable def scale (r : ℕ) := (2:ℝ)^r/den r

lemma dpos (z : 0 < r) : 0 < den r := sub_pos.mpr (one_lt_pow₀ (by norm_num) z.ne')

lemma one_block_hit (V : Finset α) : hit V {V} = V.powerset.erase ∅ := by
  ext X
  rw [hit_mem,mem_erase,mem_powerset]
  simp only [mem_singleton,forall_eq]
  exact ⟨fun h => ⟨fun e => h.2 (by simp [e]),h.1⟩,fun h =>
    ⟨h.2,fun d => h.1 (eq_empty_of_forall_notMem fun j y =>
      disjoint_left.mp d y (h.2 y))⟩⟩

lemma hit_block_card (x : #X = r) : (#(hit X {X}):ℝ) = den r := by
  rw [one_block_hit,card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset,x,
    Nat.cast_sub Nat.one_le_two_pow]
  simp [den]

lemma block_score (X : Finset α) (q : α → ℝ) :
    score X q (hit X {X}) = ∑ j ∈ X, q j := by
  rw [one_block_hit,score]
  refine sum_congr rfl fun j hj => ?_
  have e := cube_mark hj
  rw [mark,← add_sum_erase _ _ (show ∅ ∈ X.powerset from
    mem_powerset.mpr (empty_subset _)),ite_eq_right (notMem_empty _)] at e
  rw [mark,show (∑ x ∈ X.powerset.erase ∅, if j ∈ x then (1:ℝ) else -1) = 1 by
    linarith only [e],mul_one]

def Apart (P : CubeFamily α) : Prop :=
  ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y

lemma split_assignment (a : insert X P ⊆ V.powerset)
    (b : Apart (insert X P)) (e : X ∉ P) :
    X ⊆ V ∧ P ⊆ (V \ X).powerset ∧ Apart P := by
  refine ⟨mem_powerset.mp (a (mem_insert_self ..)),fun Y y => ?_,
    fun Y y Z z => b Y (mem_insert_of_mem y) Z (mem_insert_of_mem z)⟩
  have t := b Y (mem_insert_of_mem y) X (mem_insert_self ..) (fun h => e (h ▸ y))
  exact mem_powerset.mpr fun j h => mem_sdiff.mpr
    ⟨mem_powerset.mp (a (mem_insert_of_mem y)) h,disjoint_left.mp t h⟩


theorem hit_values (a : P ⊆ V.powerset) (b : Apart P) (x : ∀ W ∈ P, #W = r)
    (z : 0 < r) (q : α → ℝ) :
    scale r ^ #P * #(hit V P) = (2:ℝ)^#V ∧
    den r * score V q (hit V P) = #(hit V P) * ∑ W ∈ P, ∑ j ∈ W, q j := by
  induction P using Finset.induction_on generalizing V with
  | empty =>
    rw [show hit V ∅ = V.powerset by simp [hit],card_powerset,cube_score]
    simp
  | @insert X P o ih =>
    obtain ⟨f,y,g⟩ := split_assignment a b o
    have l := x _ (mem_insert_self ..)
    obtain ⟨s,h⟩ := ih y g (fun W w => x _ (mem_insert_of_mem w))
    have d : Disjoint X (V \ X) :=
      disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i
    have e := union_sdiff_of_subset f
    have t := hit_product (singleton_subset_iff.mpr
      (mem_powerset.mpr (Subset.rfl : X ⊆ X))) y
    rw [e,singleton_union] at t
    have p := box_score d (A:=hit X {X}) hit_fit (B:=hit (V \ X) P) hit_fit q
    rw [e] at p
    rw [t,p,box_card d hit_fit hit_fit,Nat.cast_mul,block_score,hit_block_card l,
      card_insert_of_notMem o,sum_insert o]
    constructor
    · have m : #(V \ X) + r = #V := l ▸ card_sdiff_add_card_eq_card f
      rw [pow_succ,← m,pow_add,← s]
      have v : scale r * den r = (2:ℝ)^r := div_mul_cancel₀ _ (dpos z).ne'
      rw [← v]
      ring
    linear_combination den r * h

end Frankl.SparseFailure
