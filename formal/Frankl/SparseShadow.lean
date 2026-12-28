module

public import Frankl.SparseCharge

/-!
# The sparse branch and the average over nonempty members
-/

@[expose] public section
namespace Frankl.MinimumShadow
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

/-- There is spare room in the sparse branch, proportional to the upper face. -/
theorem sparse_increment (a : A ⊆ V.powerset) (p : B ⊆ V.powerset) (j : Stable A B)
    (small : 3*#(cone V B) ≤ 2^#V) (d : Controls V A B)
    (size : 25*((#A:ℝ)+#B) ≤ 2^#V*2) :
    ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+283/100*#B ≤ 2*(mass B+#B) := by
  by_cases z : #B = 0
  · rw [card_eq_zero.mp z]
    simp [mass]
  have pos : 0 < #B := Nat.pos_of_ne_zero z
  have pb : 0 < (#B:ℝ) := by exact_mod_cast pos
  have f := budget p j d small
  rcases le_total (5*#(cone V B)) (2^#V) with h|h
  · obtain ⟨q,r,s,t⟩ := upper_cost p a j pos 5 (by decide) h
    norm_num at s
    have c := charge (by positivity) pb r (by linarith only [s,pb])
    have u := f.five (by exact_mod_cast h)
    unfold surplus at u
    linarith only [t,c,u,mul_le_mul_of_nonneg_left log_three pb.le,pb]
  obtain ⟨q,r,s,t⟩ := upper_cost p a j pos 3 (by decide) small
  norm_num at s
  have c := partial_charge (by positivity) pb r s
  have u := f.five_rate (by exact_mod_cast h)
  unfold surplus at u
  have e := thin _ _ (by positivity) size
  linarith only [t,c,u,mul_le_mul_of_nonneg_left e pb.le,pb]

theorem total_part (cl : Joined P) (r : Reduces P) (e : ∅ ∉ P) (V : Finset α) :
    (#(P ∩ V.powerset):ℝ)*lg #(P ∩ V.powerset)+14/5*#(P ∩ V.powerset)
      ≤ 2*mass (P ∩ V.powerset) := by
  rcases le_total (2^#V) (25*(#(P ∩ V.powerset):ℝ)) with lo|lo
  · exact dense (scores cl r e V) lo
  by_cases s : V.Nonempty
  · obtain ⟨i,u,b,t⟩ := minimum r s
    have ih := total_part cl r e (V.erase i)
    have eq := stack_identity P (notMem_erase i V)
    rw [insert_erase u] at eq
    have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
    have g : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
    rw [eq,stack_size (notMem_erase i V) a g,Nat.cast_add,← card_erase_add_one u,pow_succ] at lo
    have y := sparse_increment a g (stable_face cl i _) b.le t lo
    rw [eq,stack_size (notMem_erase i V) a g,Nat.cast_add,mass_stack (notMem_erase i V) a g]
    linarith only [ih,y,Nat.cast_nonneg (α:=ℝ) #(face₁ i (V.erase i) P)]
  have k : P ∩ V.powerset = ∅ := by
    rw [not_nonempty_iff_eq_empty.mp s]
    ext X
    simp only [mem_inter,mem_powerset,subset_empty,notMem_empty,iff_false]
    rintro ⟨p,rfl⟩
    exact e p
  simp [k,mass]
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

theorem total (cl : Joined P) (r : Reduces P) (e : ∅ ∉ P) :
    (#P:ℝ)*lg #P+14/5*#P ≤ 2*mass P := by
  have h : P ⊆ (P.biUnion id).powerset := fun X x =>
    mem_powerset.mpr fun _ y => mem_biUnion.mpr ⟨X,x,y⟩
  simpa only [inter_eq_left.mpr h] using total_part cl r e (P.biUnion id)

end Frankl.MinimumShadow
