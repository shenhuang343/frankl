module

public import Frankl.PairThreshold

/-!
# An integer table for the strengthened energy inequality
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

/- Entry zero starts at the right, with six decimal digits per entry.
The list in the accompanying proof first subtracts the term 40 i². -/
def code : ℕ :=
  163840159118154396149734145072140555136044131606127168122954118740114605110480106505102532098626094720091124087528084002080480077110073752070476067200064152061104058132055168052352049536046784044032041664039296036992034688032532030384028312026240024396022552020790019040017442015848014324012800011586010372009225008080007085006100005194004288003606002924002315001712001254000796000398000000

def node (i : ℕ) := code / (1000000^i) % 1000000

def allTo (p : ℕ → Bool) : ℕ → Bool
  | 0 => p 0
  | n+1 => p (n+1) && allTo p n

lemma entry {p : ℕ → Bool} {i n : ℕ} (e : allTo p n) (u : i ≤ n) : p i := by
  induction n with
  | zero => rwa [show i = 0 by omega]
  | succ n ih =>
    rw [allTo,Bool.and_eq_true] at e
    rcases u.eq_or_lt with h|h
    · exact h.symm ▸ e.1
    exact ih e.2 (Nat.le_of_lt_succ h)

def ordered (i j : ℕ) :=
  2*(node ((i+j)/2)+node ((i+j+1)/2)) + 40*(j-i)^2 ≤
    2*(node i+node j)+max (96*(j-i)+(j-i)^2) (64*(j-i)+2*(j-i)^2)

instance (i j : ℕ) : Decidable (ordered i j) := by unfold ordered;infer_instance

set_option maxHeartbeats 1600000 in
theorem gridCheck :
    allTo (fun j => allTo (fun i => decide (ordered i j)) j) 64 := by
  decide +kernel

lemma grid {i j : ℕ} (a : i ≤ j) (b : j ≤ 64) : ordered i j :=
  of_decide_eq_true (entry (p:=fun i => decide (ordered i j)) (n:=j)
    (entry (p:=fun j => allTo (fun i => decide (ordered i j)) j) (n:=64) gridCheck b) a)

lemma differences {j : ℕ} (h : j ≤ 62) :
    2*node (j+1) ≤ node j + node (j+2) := by
  have e : allTo (fun j => decide (2*node (j+1) ≤ node j + node (j+2))) 62 := by
    decide +kernel
  exact of_decide_eq_true (entry e h)

lemma value_small {i : ℕ} (a : i ≤ 8) : 248*i + 36*i^2 ≤ node i := by
  have e : allTo (fun i => decide (248*i + 36*i^2 ≤ node i)) 8 := by decide +kernel
  exact of_decide_eq_true (entry e a)

lemma opposite {i : ℕ} (a : i ≤ 64) :
    node (64-i) + 40*i^2 = node i + 40*(64-i)^2 := by
  have e : allTo (fun i => decide (node (64-i) + 40*i^2 = node i + 40*(64-i)^2)) 64 := by
    decide +kernel
  exact of_decide_eq_true (entry e a)

end Frankl.PairGrid
