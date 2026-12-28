module

public import Frankl.SplitLines

/-!
# Induction on the remaining columns with a pair of bounds at every scale
-/

@[expose] public section
namespace Frankl.BinaryGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage EdgeStability WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma split_cost (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (h : Stable A B)
    (r : Reduces P) (s : A ⊆ P) (small : 3*#(cone V B) ≤ 2^#V)
    (size : 5 ≤ #A+#B) (ind : 3 ≤ #A → Lines #A (mass A)) :
    Lines (#A+#B) (mass A + mass B + #B) := by
  by_cases z : #B = 0
  · rw [card_eq_zero.mp z]
    simpa [mass] using ind (by omega)
  have pos : 0 < #B := by omega
  rcases lt_or_ge #A 3 with t|t
  · exact small_lines (by exact_mod_cast (show #A ≤ 2 by omega)) (by exact_mod_cast size)
      (small_face r s (by omega)) (one_third b h.1 pos small)
  let q := max #A (3*#B)
  have x : #A ≤ q := le_max_left ..
  have y : 3*#B ≤ q := le_max_right ..
  have e : q*#(cone V B) ≤ #B*2^#V := by
    unfold q
    rcases le_total #A (3*#B) with u|u
    · rw [max_eq_right u,mul_comm 3 #B,mul_assoc]
      exact Nat.mul_le_mul_left _ small
    rw [max_eq_left u]
    exact UnionImage.stable h a b
  rw [add_assoc]
  exact (budget b h.1 pos y e).split (ind t) (by exact_mod_cast x)

theorem pair_induction (cl : Joined P) (r : Reduces P) (V : Finset α)
    (lo : 3 ≤ #(P ∩ V.powerset)) :
    Lines #(P ∩ V.powerset) (mass (P ∩ V.powerset)) := by
  by_cases hi : #(P ∩ V.powerset) ≤ 4
  · exact base_lines (closed_part cl V) r inter_subset_left lo hi
  have s : V.Nonempty := by
    by_contra! t
    have c := card_le_card (inter_subset_right (s₁:=P) (s₂:=V.powerset))
    rw [card_powerset,show #V = 0 by simp [t],pow_zero] at c
    omega
  obtain ⟨i,u,b⟩ := pick r s
  have ih := pair_induction cl r (V.erase i)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have g : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  rw [eq,stack_size (notMem_erase i V) a g] at hi ⊢
  rw [mass_stack (notMem_erase i V) a g,Nat.cast_add]
  exact split_cost a g (stable_face cl i _) r inter_subset_left b.le (by omega) ih
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

theorem all_lines (cl : Joined P) (m : 3 ≤ #P) (r : Reduces P) : Lines #P (mass P) := by
  have p : P ⊆ (P.biUnion id).powerset :=
    fun X x => mem_powerset.mpr fun _ u => mem_biUnion.mpr ⟨X,x,u⟩
  have t := pair_induction cl r (P.biUnion id)
  rw [inter_eq_left.mpr p] at t
  exact t m

theorem internal_gap (cl : Joined P) (m : 3 ≤ #P) (r : Reduces P) :
    (#P:ℝ)*lg #P/2 + 53*#P/48 + 5/4 ≤ mass P :=
  (all_lines cl m r).lower (by omega)


end Frankl.BinaryGap
