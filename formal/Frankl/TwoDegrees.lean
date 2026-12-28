module

public import Frankl.DegreeRemainder

/-!
# Minimality from the two prescribed local counts
-/

@[expose] public section
namespace Frankl.Critical
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a h r : ℕ}

def degreeTarget (S : Finset α) (a : ℕ) (i : α) : ℕ := a + if i ∈ S then 1 else 0

def AdjacentDegrees (V S : Finset α) (P : CubeFamily α) (a h : ℕ) :=
  ∀ i ∈ V, #(P.filter (i ∈ ·)) = degreeTarget S a i ∧
    ∑ X ∈ P with i ∈ X, #((X.erase i) ∩ S) = degreeTarget S a i*h

lemma target_sum (S X : Finset α) (a : ℕ) :
    ∑ j ∈ X, degreeTarget S a j = #X*a + #(X ∩ S) := by
  unfold degreeTarget
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter]
  simp

theorem counts_tight (p : Uniform P r) (g : AdjacentDegrees V S P a h)
    (e : 2^r-1 = r*a+h) :
    Tight V P r (fun i => (degreeTarget S a i : ℝ)) := by
  intro i hi
  have t : ∑ X ∈ P with i ∈ X, (∑ j ∈ X.erase i, degreeTarget S a j) =
      (2^r-1)*degreeTarget S a i := by
    rw [sum_congr (rfl : P.filter (i ∈ ·) = _) (g:=fun X => r*a+#((X.erase i) ∩ S))
      (fun X x => by
        obtain ⟨y,z⟩ := mem_filter.mp x
        rw [target_sum,card_erase_of_mem z,p _ y,Nat.add_sub_cancel]),
      sum_add_distrib,sum_const,smul_eq_mul,(g i hi).1,(g i hi).2,e]
    ring
  unfold neighbours
  have u := congrArg Nat.cast (α:=ℕ) (β:=ℝ) t
  push_cast [Nat.one_le_two_pow] at u
  exact u

theorem minimal_of_counts [Infinite α] (v : V.Nonempty) (f : P ⊆ V.powerset)
    (p : Uniform P r) (z : 3 ≤ r) (m : h < r) (e : 2^r-1 = r*a+h)
    (l : SimpleLinks V P) (o : Connected V P) (g : AdjacentDegrees V S P a h) :
    FC V P ∧ ∀ H ⊂ P, ¬Pass (H.biUnion id) H ∧ ¬FC (H.biUnion id) H := by
  have y := (optimal_degree z e m).2.1
  have k : ∀ i ∈ V, (degreeTarget S a i:ℝ) = a ∨
      (degreeTarget S a i:ℝ) = a+1 := by
    intro i _
    by_cases x : i ∈ S <;> simp [degreeTarget,x]
  obtain ⟨b,t⟩ := adjacent (a:ℝ) (by exact_mod_cast (show 1 ≤ a by omega)) k
  exact tight_minimal v f p (by omega) t (counts_tight p g e) o l
    (fun _ => Nat.cast_nonneg _) b

end Frankl.Critical
