module

public import Frankl.ShortDefect

/-!
# Near-minimal gap forces concentration at density five sixteenths
-/

@[expose] public section
namespace Frankl.MeanStability
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma restrict_twice (P : CubeFamily α) (h : U ⊆ V) :
    (P ∩ V.powerset) ∩ U.powerset = P ∩ U.powerset := by
  have a : U.powerset ⊆ V.powerset := fun _ u => mem_powerset.mpr ((mem_powerset.mp u).trans h)
  rw [inter_assoc,inter_eq_right.mpr a]

theorem concentration (rule : Data α) {P : CubeFamily α} {V : Finset α} (cl : Joined P) (red : Reduces P)
    (p : P ⊆ V.powerset) (m : 10 ≤ #P) : Concentrated P V := by
  have k : 6 ≤ #V := counts cl red V (by rwa [inter_eq_left.mpr p])
  rcases k.eq_or_lt with g|g
  · exact first_case rule cl red p m (Or.inl g.symm)
  rcases le_or_gt #P 12 with s|s
  · exact first_case rule cl red p m (Or.inr s)
  rcases le_total (2^#V) (39/5*(#P:ℝ)) with y|y
  · exact finite_range rule cl red p g m y
  obtain ⟨i,h,f,c⟩ := minimum red (card_pos.mp (by omega) : V.Nonempty)
  let A := P ∩ (V.erase i).powerset
  let B := face₁ i (V.erase i) P
  have a : A ⊆ (V.erase i).powerset := inter_subset_right
  have b : B ⊆ (V.erase i).powerset := filter_subset ..
  have e := notMem_erase i V
  have j := stable_face cl i (V.erase i)
  have ca : Joined A := closed_part cl _
  have ra : Reduces A := downward red inter_subset_left
  have eq : P = stack i A B := by
    have u := stack_identity P e
    rwa [insert_erase h,inter_eq_left.mpr p] at u
  have length : #P = #A+#B := by rw [eq,stack_size e a b]
  have w : AverageGap.mass P = AverageGap.mass A+AverageGap.mass B+#B := by
    rw [eq,mass_stack e a b]
  rw [length,Nat.cast_add,← card_erase_add_one h,pow_succ'] at y
  rcases le_or_gt #A 9 with l|l
  · rw [length] at s
    have v := split_few rule.sparse a b j f.le c l s y
    apply trivial_case m
    rw [length,Nat.cast_add,w]
    exact lower_few ca ra l (by exact_mod_cast (show 13 ≤ #A+#B from s)) v
  obtain ⟨U,u,d⟩ := concentration rule ca ra a l
  refine ⟨U,u.trans (erase_subset _ _),?_⟩
  have e' : A ∩ U.powerset = P ∩ U.powerset := restrict_twice _ u
  rw [length,Nat.cast_add,w,← e']
  refine paid d (by positivity) ?_
  linarith only [on_tail rule.sparse a b j f.le c y]
termination_by #V
decreasing_by exact card_erase_lt_of_mem h

theorem stability (rule : Data α) (cl : Joined P) (red : Reduces P)
    (p : P ⊆ V.powerset) (m : 10 ≤ #P) :
    ∃ U ⊆ V, let a := #(P ∩ U.powerset)
              (#P:ℝ)-a+|(a:ℝ)-5/16*2^#U| <
                12000*#P*(ClassAverage.gap P-DenseLimit.target/2) := by
  obtain ⟨U,u,t⟩ := concentration rule cl red p m
  refine ⟨U,u,?_⟩
  dsimp only
  have h : 0 < (#P:ℝ) := by exact_mod_cast (show 0 < #P by omega)
  unfold ClassAverage.gap
  rw [show 12000*(#P:ℝ)*(AverageGap.mass P/#P-lg #P/2-DenseLimit.target/2) =
      6000*defect #P (AverageGap.mass P) by unfold defect;field_simp;ring]
  exact t


end Frankl.MeanStability
