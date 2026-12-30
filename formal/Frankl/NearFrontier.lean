module

public import Frankl.NearSize
public import Frankl.NearEx6
public import Frankl.NearEx7

/-!
# The complete size tradeoff for the problem of Blok
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}
variable {I : Plan n} {a b : Entry n} {f : Fin n ↪ α} {N : ℕ}

theorem six_feasible [Infinite α] (e : Fin 4 ↪ α) : Feasible e 6 201 := ex6.feasible e

theorem seven_feasible [Infinite α] (e : Fin 4 ↪ α) : Feasible e 7 153 := ex7.feasible e

/-- The budgets count external columns and total rows. The family has exactly the
two indicated three-sets and none of the four marks reaches half. -/
theorem frontier [Infinite α] (e : Fin 4 ↪ α) (n N : ℕ) : Feasible e n N ↔
    (6 ≤ n ∧ 201 ≤ N) ∨ (7 ≤ n ∧ 153 ≤ N) ∨ (8 ≤ n ∧ 137 ≤ N) := by
  constructor
  · rintro ⟨H,c,s,d,y,w⟩
    have h := frontier_lower c s d
    omega
  rintro (⟨v,w⟩|⟨v,w⟩|⟨v,w⟩)
  · exact (six_feasible e).increase v w
  · exact (seven_feasible e).increase v w
  exact (eight_feasible e).increase v w


end Frankl.NearOverlap
