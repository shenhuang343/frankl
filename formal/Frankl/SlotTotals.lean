module

public import Frankl.SlotBound

/-!
# Incidence and neighbour totals in the two constructions
-/

@[expose] public section
namespace Frankl.Critical
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a h b c z t d e x : ℕ}

lemma low_slots (p : (h+1)*c+z = a+t) (g : t ≤ h*c) :
    c+z+(h*c-t) = a ∧ h*z+(h+1)*(h*c-t)+t = a*h := by
  have l := Nat.sub_add_cancel g
  constructor
  · rw [Nat.add_mul,Nat.one_mul] at p
    omega
  nlinarith only [l,p,congrArg (h*·) p,congrArg ((h+1)*·) l]

lemma high_slots (k : 0 < h) (p : (b+1)*e ≤ d) :
    b*e+(d-(b+1)*e)+e = d ∧
    (h-1)*(b*e)+h*(d-(b+1)*e)+(b+h)*e = d*h := by
  have l := Nat.sub_add_cancel p
  constructor
  · rw [Nat.add_mul,Nat.one_mul] at *
    omega
  have m := Nat.sub_add_cancel k
  nlinarith only [congrArg (h*·) l,congrArg (·*(b*e)) m]

/-- Cross multiplication of both incidence counts, with high/low ratio X/(D*B)
and mean high parameter Z*D*H/((B+1)*X). -/
lemma match_mixed (D B H X Z U : ℚ) (d : D ≠ 0) (b : 0 < B) (x : X ≠ 0)
    (p : H*Z+(H+1)*U = X) :
    let R := X/(D*B)
    let E := Z*D*H/((B+1)*X)
    H*Z = (B+1)*R*(B*E) ∧ (H+1)*U = B*R*(D-(B+1)*E) := by
  have g : B+1 ≠ 0 := by linarith only [b]
  have y := b.ne'
  dsimp
  constructor
  · field_simp
  rw [eq_sub_of_add_eq' p]
  field_simp

end Frankl.Critical
