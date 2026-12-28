module

public import Frankl.LeastCopies

/-!
# A base family with a finite list of tests
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β γ : Type*} {R : β → CubeFamily α} {D : γ → CubeFamily α}

structure ListOn (V : Finset α) (B : CubeFamily α) (R : β → CubeFamily α) : Prop where
  fit : B ⊆ V.powerset
  closed : Joined B
  empty : ∅ ∈ B
  fits : ∀ u, R u ⊆ V.powerset
  joins : ∀ u, Joined (R u)
  sub : ∀ u, B ⊆ R u

def Wins [Fintype β] (V : Finset α) (B : CubeFamily α) (R : β → CubeFamily α) : Prop :=
  ∀ j ∈ V, (∑ u, mark j (R u)) ≤ 0 ∧ mark j B + (∑ u, mark j (R u)) < 0

lemma ListOn.positive (p : ListOn V B R) (u : β) : 0 < #(R u) :=
  card_pos.mpr ⟨∅, p.sub u p.empty⟩

lemma pair_list (p : ListOn V B R) (q : ListOn W C D) :
    ListOn (V ∪ W) (box B C) (fun u : β ⊕ γ => Sum.elim
      (fun v => box (R v) W.powerset) (fun v => box V.powerset (D v)) u) := by
  have j (S : Finset α) : Joined S.powerset := fun _ a _ b =>
    mem_powerset.mpr (union_subset (mem_powerset.mp a) (mem_powerset.mp b))
  refine ⟨box_fit p.fit q.fit,box_closed p.closed q.closed,
    by simpa using box_intro p.empty q.empty,?_,?_,?_⟩
  · rintro (u|u)
    · exact box_fit (p.fits _) Subset.rfl
    exact box_fit Subset.rfl (q.fits _)
  · rintro (u|u)
    · exact box_closed (p.joins _) (j W)
    exact box_closed (j V) (q.joins _)
  intro u Z z
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim z
  cases u with
  | inl u => exact box_intro (p.sub u x) (q.fit y)
  | inr u => exact box_intro (p.fit x) (q.sub u y)

lemma wins_transfer {a b x y : ℝ} (p : 0 < a) (d : a ≤ b) (t : y ≤ 0) (u : x+y < 0) :
    b*y ≤ 0 ∧ a*x + b*y < 0 := by
  have g := mul_le_mul_of_nonpos_right d t
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (p.le.trans d) t,
    by linarith only [mul_neg_of_pos_of_neg p u,g]⟩


lemma box_mark_right (d : Disjoint V W) (b : B ⊆ V.powerset) (c : C ⊆ W.powerset) (u : j ∈ W) :
    mark j (box B C) = #B * mark j C := by rw [box_symm,box_mark d.symm c b u]

theorem pair_wins [Fintype β] [Fintype γ] (p : ListOn V B R) (q : ListOn W C D)
    (d : Disjoint V W) (w : Wins V B R) (z : Wins W C D) :
    Wins (V ∪ W) (box B C) (fun u : β ⊕ γ => Sum.elim
      (fun v => box (R v) W.powerset) (fun v => box V.powerset (D v)) u) := by
  intro j hj
  rw [Fintype.sum_sum_type]
  rcases mem_union.mp hj with h|h
  · simp only [Sum.elim_inl,Sum.elim_inr,box_mark d p.fit q.fit h,
      box_mark d (p.fits _) Subset.rfl h,box_mark d Subset.rfl (q.fits _) h,
      cube_mark h,mul_zero,sum_const_zero,add_zero,← mul_sum]
    refine wins_transfer ?_ (by exact_mod_cast card_le_card q.fit) (w j h).1 (w j h).2
    exact_mod_cast (card_pos.mpr ⟨_,q.empty⟩ : 0 < #C)
  simp only [Sum.elim_inl,Sum.elim_inr,box_mark_right d p.fit q.fit h,
    box_mark_right d (p.fits _) Subset.rfl h,box_mark_right d Subset.rfl (q.fits _) h,
    cube_mark h,mul_zero,sum_const_zero,zero_add,← mul_sum]
  refine wins_transfer ?_ (by exact_mod_cast card_le_card p.fit) (z j h).1 (z j h).2
  exact_mod_cast (card_pos.mpr ⟨_,p.empty⟩ : 0 < #B)

end Frankl.RepeatedBlocks
