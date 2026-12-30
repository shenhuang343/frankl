module

public import Frankl.NearSupports

/-!
# Saving even one external column costs at least sixteen rows
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

theorem Problem.labels (r : Problem e H k Z) (n : #H < 98 + 55*k) : fresh k ≤ #Z := by
  obtain ⟨_,a,b⟩ := r.near n
  have h := r.lower.2.2
  have x := r.meet n r.crosses.1
  have y := r.meet n r.crosses.2.1
  have z := r.meet n r.crosses.2.2
  have t := triple_bound (fun v => (mem_others.mp (mem_negative.mp v).1).1 rfl)
    (fun v => (group_live v).1 rfl) (fun v => (group_live v).1 rfl)
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) x y z
  rw [a,b,show k+1+1=k+2 by omega] at t
  have m : Nat.clog 2 (5*k+7) ≤ Nat.clog 2 (#(negative e H Z)+1) := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact (show 5*k+7 ≤ #(negative e H Z)+1 by omega).trans (Nat.le_pow_clog (by decide) _)
  unfold fresh
  omega

theorem exact_gap (c : Joined H) (a : part e H ∅ = core) (u : Deficit e H k)
    (l : #(outside e H) < fresh k) : 98 + 55*k ≤ #H := by
  obtain ⟨Z,z,_,p⟩ := forced_cube c a u
  have r : Problem e H k Z := ⟨c,a,u,p⟩
  by_contra! n
  exact l.not_ge ((r.labels n).trans (card_le_card (tag_outside z)))

theorem gap_bound (c : Joined H) (s : Triples e H) (u : Deficit e H k)
    (k0 : 0 < k) (l : #(outside e H) < fresh k) : 98 + 55*k ≤ #H := by
  by_cases x : ∅ ∈ H
  · exact exact_gap c (internal c (s.core_in c x) u k0) u l
  have w := missing c s u x
  omega

theorem seven_external (c : Joined H) (s : Triples e H) (u : Deficit e H 1)
    (v : #(outside e H) ≤ 7) : 153 ≤ #H :=
  gap_bound c s u (by decide) (by rw [fresh_first];omega)


end Frankl.NearOverlap
