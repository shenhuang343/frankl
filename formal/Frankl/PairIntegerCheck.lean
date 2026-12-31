module

public import Frankl.PairLargest

/-!
# An integer test for two successive splits on at most nine coordinates
-/

@[expose] public section
namespace Frankl.PairEnumeration
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {k n c l j v q d r : ℕ}

def rate (k : ℕ) : ℕ := if k ≤ 72 then 220 else if k ≤ 77 then 230 else 235
def fixedRate (k : ℕ) : ℕ := if k ≤ 72 then 244 else 250
def sideSize (k : ℕ) : ℕ := if k ≤ 72 then 13 else if k ≤ 77 then 14 else 16
def budget (c k : ℕ) : ℕ :=
  ((750-fixedRate k*c)*k+(rate k-1))/rate k
def edges (n k : ℕ) : ℕ := (phi n k).toNat
def rest (n k l q : ℕ) : ℕ := q-(k-2*l)-edges n l

def pass (n k l q : ℕ) : Bool :=
  decide (2*l ≤ k) && decide (k-l ≤ 2^n) &&
  decide (45*k*(2^(n+1)-k) ≤ (9*2^(n+1)+q+30*(k-2*l))*q) &&
  decide ((k-2*l)+edges n l+edges n (k-l) < q)

def secondPass (c k l : ℕ) : Bool :=
  c == 2 || (List.range 41).any fun j =>
    decide (k-l-2*j ≤ k-2*l) && pass (7-c) (k-l) j (rest (8-c) k l (budget c k))

def admissible (c k l : ℕ) : Bool :=
  decide (sideSize k ≤ l) && pass (8-c) k l (budget c k) && secondPass c k l

def holds (c k l : ℕ) : Bool :=
  !(admissible c k l) || (c == 2 && k == 80 && l == 16)

def allChecked : Bool :=
  (List.range 3).all fun c => (List.range 23).all fun a =>
    (List.range 41).all fun l => holds c (58+a) l

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem check : allChecked = true := by decide +kernel


end Frankl.PairEnumeration
