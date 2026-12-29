module

public import Frankl.FloorFeasible

/-!
# Attainment and soundness for the finite upper program
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r M : ℕ} {p : Fin M → ℝ} {v : ℝ} {z : 0 < M}

lemma price_all_closed {X : Type*} {Y : Sort*} [TopologicalSpace X] {P : X → Y → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

lemma floor_closed (r : ℕ) (z : 0 < M) (v : ℝ) :
    IsClosed {p | FloorLP r z p v} := by
  unfold FloorLP
  simp only [Set.ofPred_and]
  refine IsClosed.inter (price_all_closed fun i => ?_) (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_and]
    exact (isClosed_le continuous_const (continuous_apply _)).inter
      (isClosed_le (continuous_apply _) continuous_const)
  · apply price_all_closed
    intro i
    apply price_all_closed
    intro j
    apply price_all_closed
    intro l
    apply price_all_closed
    intro _
    exact isClosed_le ((continuous_apply (A:=fun _ : Fin M => ℝ) i).add (continuous_apply j)) (continuous_apply l)
  apply price_all_closed
  intro w
  apply price_all_closed
  intro _
  exact isClosed_le continuous_const
    (continuous_finsetSum univ (fun _ _ => continuous_const.mul (continuous_apply _)))

def highTick (z : 0 < M) : Fin M := ⟨M-1,Nat.sub_lt z zero_lt_one⟩

lemma FloorLP.trim (x : FloorLP r z p v) : FloorLP r z p (p (highTick z)) := by
  refine ⟨?_,x.2⟩
  intro i
  refine ⟨(x.1 i).1,?_⟩
  refine (le_add_of_nonneg_right (x.1 ⟨0,z⟩).1).trans (x.pair _ _ _ ?_)
  simp only [highTick]
  omega

theorem upper_program (h : 2 ≤ r) (z : 0 < M) (g : den r ≤ M) :
    ∃ U, IsLeast {v | ∃ p, FloorLP r z p v} U ∧ threshold r ≤ U := by
  let K := (M:ℝ)*((r:ℝ)+1)
  let S := {p | FloorLP r z p K}
  have m : S ⊆ Set.Icc 0 (fun _ => K) :=
    fun _ x => ⟨fun i => (x.1 i).1,fun i => (x.1 i).2⟩
  have c : IsCompact S := isCompact_Icc.of_isClosed_subset (floor_closed r z K) m
  obtain ⟨p,t,d⟩ := c.exists_isMinOn ⟨_,floor_feasible z g⟩
    (continuous_apply (highTick z)).continuousOn
  have b : FloorLP r z p K := t
  refine ⟨p (highTick z),⟨⟨p,b.trim⟩,?_⟩,b.trim.upper h⟩
  rintro a ⟨q,u⟩
  rcases le_total K a with x|x
  · exact (b.1 _).2.trans x
  have w : q ∈ S := ⟨fun i => ⟨(u.1 i).1,(u.1 i).2.trans x⟩,u.2⟩
  exact (d w).trans (u.1 _).2


end Frankl.FiniteThreshold
