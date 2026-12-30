module

public import Frankl.OverlapLabels

/-!
# Using three disjoint supports for the prescribed multiplicities
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α}

def assign (A P Q : CubeFamily α) (B : Cells) :=
  if B = middle then A else if B = wingL then P else Q

omit [DecidableEq α] in
lemma assign_m (A P Q : CubeFamily α) : assign A P Q middle = A := by simp [assign]
omit [DecidableEq α] in
lemma assign_l (A P Q : CubeFamily α) : assign A P Q wingL = P := by
  simp [assign,show wingL ≠ middle by decide]
omit [DecidableEq α] in
lemma assign_r (A P Q : CubeFamily α) : assign A P Q wingR = Q := by
  simp [assign,show wingR ≠ middle by decide,show wingR ≠ wingL by decide]

lemma assemble (z : Z ≠ ∅) (a : Valid Z A) (p : Valid Z P) (q : Valid Z Q)
    (d : Meet Z A P) (f : Meet Z A Q) (h : Meet Z P Q)
    (na : #A = 5*k+6) (np : #P = k+1) (nq : #Q = k+1) :
    Layout Z (assign A P Q) k := by
  refine ⟨z,?_,?_,?_⟩
  · intro B b
    rcases b with rfl|rfl|rfl <;> simp only [assign_m,assign_l,assign_r] <;> assumption
  · intro B L b l n
    rcases b with rfl|rfl|rfl <;> rcases l with rfl|rfl|rfl <;>
      simp only [assign_m,assign_l,assign_r] <;> first
        | exact (n rfl).elim
        | exact d
        | exact f
        | exact h
        | exact d.symm
        | exact f.symm
        | exact h.symm
  intro B b
  rcases b with rfl|rfl|rfl
  · simp [assign_m,na,runs]
  · simp [assign_l,np,runs,show wingL ≠ middle by decide]
  simp [assign_r,nq,runs,show wingR ≠ middle by decide]

lemma positive_bits {n : ℕ} (d : 1 < n) : 0 < Nat.clog 2 n := by
  by_contra! h
  have v := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
  rw [pow_zero] at v
  omega

lemma fresh_pos (k : ℕ) : 0 < fresh k := by
  unfold fresh
  have h := positive_bits (show 1 < 5*k+7 by omega)
  omega


end Frankl.TwoTriples
