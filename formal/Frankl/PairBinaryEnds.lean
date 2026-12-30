module

public import Frankl.PairChoiceRows

/-!
# Final binary segments with small imbalance on their two lowest bits
-/

@[expose] public section
namespace Frankl.PairCore
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}

structure Segment (n k : ℕ) (D : CubeFamily ℕ) : Prop extends Cut (range n) D where
  size : #D = k
  sum : FinerFC.total (range n) D = (phi n k : ℝ)
  bit : ∀ j ∈ range n, mark j D ≤ (2:ℝ)^j

lemma cut_stack (i : α) (a : Cut V A) (b : Cut V B) (l : A ⊆ B) :
    Cut (insert i V) (stack i A B) := by
  refine ⟨stack_fit _ a.fit b.fit,?_⟩
  intro X x j hj
  rcases mem_union.mp x with h|h
  · rcases mem_insert.mp hj with e|r
    · rw [e]
      exact mem_union_right _ (mem_image_of_mem _ (l h))
    exact mem_union_left _ (a.rises _ h _ r)
  exact mem_union_right _ ((fixed_cut i b).rises _ h _ hj)

lemma total_cube (V : Finset α) : FinerFC.total V V.powerset = 0 :=
  sum_eq_zero fun _ h => cube_mark h

lemma segment_lower {D : CubeFamily ℕ} (z : Segment n k D) (h : k ≤ 2^n) :
    Segment (n+1) k (stack n ∅ D) := by
  have o := notMem_range_self (n:=n)
  have b : (∅ : CubeFamily ℕ) ⊆ (range n).powerset := empty_subset _
  have c : Cut (range n) ∅ := ⟨b,fun _ x => False.elim (notMem_empty _ x)⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [range_add_one]
    exact cut_stack n c z.toCut (empty_subset _)
  · rw [stack_size o b z.fit,z.size,card_empty,zero_add]
  · rw [range_add_one,stack_total o b z.fit,mark_stack o b z.fit,z.sum,z.size,climb]
    have e : FinerFC.total (range n) ∅ = 0 := by simp [FinerFC.total,mark]
    rw [e,card_empty]
    push_cast
    ring
  intro j hj
  rw [range_add_one] at hj
  rcases mem_insert.mp hj with w|w
  · rw [w,mark_stack o b z.fit,z.size,card_empty,Nat.cast_zero,sub_zero]
    exact_mod_cast h
  rw [other_mark o b z.fit _ w]
  simpa [mark] using z.bit j w

lemma upper_phi (h : k ≤ 2^n) :
    phi (n+1) (2^n+k) = phi n k + (2:ℤ)^n - k := by
  have g : 2^n+k ≤ 2^(n+1) := by rw [pow_succ];omega
  rw [← EdgeStability.reflection g,show 2^(n+1)-(2^n+k)=2^n-k by rw [pow_succ];omega,
    climb,EdgeStability.reflection h,Int.natCast_sub h]
  push_cast
  ring

lemma segment_upper {D : CubeFamily ℕ} (z : Segment n k D) (h : k ≤ 2^n) :
    Segment (n+1) (2^n+k) (stack n D (range n).powerset) := by
  have o := notMem_range_self (n:=n)
  have b := cut_cube (range n)
  refine ⟨?_,?_,?_,?_⟩
  · rw [range_add_one]
    exact cut_stack n z.toCut b z.fit
  · rw [stack_size o z.fit b.fit,z.size,card_powerset,card_range,add_comm]
  · rw [range_add_one,stack_total o z.fit b.fit,mark_stack o z.fit b.fit,z.sum,z.size,
      upper_phi h,total_cube,card_powerset,card_range]
    push_cast
    ring
  intro j hj
  rw [range_add_one] at hj
  rcases mem_insert.mp hj with w|w
  · rw [w,mark_stack o z.fit b.fit,z.size,card_powerset,card_range]
    push_cast
    exact sub_le_self _ (by positivity)
  rw [other_mark o z.fit b.fit _ w,cube_mark w,add_zero]
  exact z.bit j w

theorem segment_exists (n k : ℕ) (h : k ≤ 2^n) : ∃ D, Segment n k D := by
  induction n generalizing k with
  | zero =>
    rcases show k = 0 ∨ k = 1 by norm_num at h;omega with rfl|rfl
    · refine ⟨∅,⟨empty_subset _,fun _ x => False.elim (notMem_empty _ x)⟩,rfl,?_,?_⟩
      · simp [FinerFC.total,phi]
      simp
    refine ⟨_,cut_cube (range 0),?_,?_,?_⟩
    · simp
    · rw [total_cube,← EdgeStability.reflection (show 1 ≤ 2^0 by decide)]
      norm_num [phi]
    simp
  | succ n ih =>
    rw [pow_succ] at h
    rcases le_total k (2^n) with l|l
    · obtain ⟨D,z⟩ := ih k l
      exact ⟨_,segment_lower z l⟩
    have a : k-2^n ≤ 2^n := by omega
    obtain ⟨D,z⟩ := ih _ a
    exact ⟨_,by simpa [Nat.add_sub_of_le l] using segment_upper z a⟩

end Frankl.PairCore
