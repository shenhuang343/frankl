module

public import Frankl.StabilityRate

/-!
# A subcube within the logarithmic edge deficit
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights AverageGap Real

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def excess (A : CubeFamily α) : ℝ := #A * lg #A - arcs A

lemma nearby (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (p : Box V P) (q : Box V Q) :
    ∃ C, Box (insert i V) C ∧
      dist (stack i A B) C ≤ dist A P + dist B Q + min (min #A #B) (dist A B) := by
  obtain ⟨C,c,k⟩ := cheapest (insert i V) (stack i A B)
  have s := k _ (box_stack hi p).1
  have t := k _ (box_stack hi q).2.1
  have u := k _ (box_stack hi p).2.2
  have v := k _ (box_stack hi q).2.2
  rw [stack_dist hi a b p.sub (empty_subset _),show dist B ∅ = #B by simp [dist]] at s
  rw [stack_dist hi a b (empty_subset _) q.sub,show dist A ∅ = #A by simp [dist]] at t
  rw [stack_dist hi a b p.sub p.sub] at u
  rw [stack_dist hi a b q.sub q.sub] at v
  have d := through A B Q
  have e := through B A P
  rw [symm B A] at e
  exact ⟨C,c,by omega⟩

lemma add_prices (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    rate * (min (min #A #B) (dist A B) : ℕ) ≤
      excess (stack i A B) - excess A - excess B := by
  have e : (dist A B:ℝ) + 2*#(A ∩ B) = (#A:ℝ) + #B := by exact_mod_cast dist_balance A B
  have r := face_rate (k:=(#(A ∩ B):ℝ)) (a:=(#A:ℝ)) (b:=(#B:ℝ))
    (by positivity) (by exact_mod_cast card_le_card inter_subset_left)
    (by exact_mod_cast card_le_card inter_subset_right)
  unfold excess
  rw [stack_size hi a b,stack_arcs hi a b]
  push_cast
  rw [show (dist A B:ℝ) = (#A:ℝ)+#B-2*#(A ∩ B) by linarith]
  linarith only [r]

/-- No closure hypotheses, restrictions on the size or small-deficit assumptions. -/
theorem nearby_cube (a : A ⊆ V.powerset) (ne : A.Nonempty) :
    ∃ C, Box V C ∧ rate * dist A C ≤ excess A := by
  induction V using Finset.induction_on generalizing A with
  | empty =>
    rcases tiny a with e|rfl
    · exact (ne.ne_empty e).elim
    refine ⟨_,box_zero _,?_⟩
    simp [excess,arcs_one,lg,dist]
  | @insert i V hi ih =>
    have x : face₀ V A ⊆ V.powerset := filter_subset ..
    have y : face₁ i V A ⊆ V.powerset := filter_subset ..
    have sel (B C : CubeFamily α) (b : B ⊆ V.powerset) (c : C ⊆ V.powerset)
        (n : (stack i B C).Nonempty) :
        ∃ H, Box (insert i V) H ∧ rate * dist (stack i B C) H ≤ excess (stack i B C) := by
      by_cases s : B.Nonempty
      · obtain ⟨P,p,l⟩ := ih b s
        by_cases t : C.Nonempty
        · obtain ⟨Q,q,r⟩ := ih c t
          obtain ⟨H,h,k⟩ := nearby hi b c p q
          refine ⟨H,h,?_⟩
          have g := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr k) positive
          rw [Nat.cast_add,Nat.cast_add] at g
          linarith only [l,r,g,add_prices hi b c]
        rw [not_nonempty_iff_eq_empty.mp t]
        refine ⟨_,(box_stack hi p).1,?_⟩
        simpa [stack] using l
      rw [not_nonempty_iff_eq_empty.mp s] at n ⊢
      have t : C.Nonempty := by
        by_contra e
        simp [stack,not_nonempty_iff_eq_empty.mp e] at n
      obtain ⟨Q,q,r⟩ := ih c t
      refine ⟨_,(box_stack hi q).2.1,?_⟩
      rw [stack_dist hi (empty_subset _) c (empty_subset _) q.sub,excess,
        stack_size hi (empty_subset _) c,stack_arcs hi (empty_subset _) c]
      simpa only [excess,arcs_zero,dist,empty_sdiff,card_empty,zero_add,empty_inter,
        mul_zero,add_zero] using r
    rw [split hi a] at ne ⊢
    exact sel _ _ x y ne

end Frankl.EdgeStability
