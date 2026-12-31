module

public import Frankl.PairIntegerCheck

/-!
# Consequences of the finite test for all allowed parameters
-/

@[expose] public section
namespace Frankl.PairEnumeration
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {k n c l j v q d r : ℕ}

theorem remaining (a : c ≤ 2) (h : 58 ≤ k) (u : k ≤ 80) (t : l ≤ 40)
    (p : admissible c k l = true) : c = 2 ∧ k = 80 ∧ l = 16 := by
  have z := List.all_eq_true.mp check c (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp z (k-58) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp g l (List.mem_range.mpr (by omega))
  rw [show 58+(k-58)=k by omega] at v
  simpa [holds,p,and_assoc] using v

lemma ok (b : 2*l ≤ k) (m : k-l ≤ 2^n)
    (e : 45*k*(2^(n+1)-k) ≤ (9*2^(n+1)+q+30*(k-2*l))*q)
    (s : (k-2*l)+edges n l+edges n (k-l) < q) :
    pass n k l q = true := by simp [pass,b,m,e,s]

lemma more (e : j ≤ 40) (b : k-l-2*j ≤ k-2*l)
    (h : pass (7-c) (k-l) j (rest (8-c) k l (budget c k)) = true) :
    secondPass c k l = true := by
  rw [secondPass,Bool.or_eq_true]
  exact .inr (List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),by simp [b,h]⟩)

lemma budget_ge (c k : ℕ) : (750-fixedRate k*c)*k ≤ rate k*budget c k := by
  have b : 0 < rate k := by unfold rate;split_ifs <;> decide
  unfold budget
  have a := Nat.mod_add_div ((750-fixedRate k*c)*k+(rate k-1)) (rate k)
  have v := Nat.mod_lt ((750-fixedRate k*c)*k+(rate k-1)) b
  omega


end Frankl.PairEnumeration
