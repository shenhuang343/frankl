module

public import Frankl.NearSix

/-!
# A small table certificate for exact two-triple examples
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


abbrev Entry (n : ℕ) := Fin 5 × Finset (Fin n)
abbrev Plan (n : ℕ) := Finset (Entry n)
def value (a : Fin 5) : Cells := ![core,middle,wingL,wingR,cube] a

variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}
variable {I : Plan n} {a b : Entry n} {f : Fin n ↪ α} {N : ℕ}

def order (u v : Fin 5) := u = 0 ∨ v = 4 ∨ u = v

lemma part_closed (u : Fin 5) : Joined (value u) := by
  revert u
  unfold LocalWeights.Joined
  decide +kernel

lemma ordered {u v : Fin 5} (h : order u v) : value u ⊆ value v :=
  (show ∀ u v : Fin 5, (u=0 ∨ v=4 ∨ u=v) → value u ⊆ value v by decide +kernel) u v h

def covers (I : Plan n) (a : Entry n) :=
  ∀ b ∈ I, ∃ d ∈ I, a.2 ∪ b.2 = d.2 ∧ order a.1 d.1 ∧ order b.1 d.1

def proper (I : Plan n) :=
  (0,∅) ∈ I ∧ (∀ a ∈ I, a = (0,∅) ∨ 4 ≤ #a.2) ∧
    ∀ a ∈ I, ∀ b ∈ I, a.2 = b.2 → a = b

def numbers (I : Plan n) (N : ℕ) :=
  (∑ a ∈ I, #(value a.1)) = N ∧
    ∀ i : Fin 4, 2 * (∑ a ∈ I, #((value a.1).filter (i ∈ ·))) + 1 = N

def chain (I : Plan n) := ∀ a ∈ I, covers I a

structure Example (I : Plan n) (N : ℕ) : Prop where
  fits : proper I
  close : chain I
  sums : numbers I N


end Frankl.NearOverlap
