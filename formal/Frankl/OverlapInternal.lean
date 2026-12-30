module

public import Frankl.OverlapLower

/-!
# A direct reduction from two triples without any density theorem
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

lemma part_below (c : Joined H) (v : ∅ ∈ part e H Z) : part e H ∅ ⊆ part e H Z := by
  intro T t
  simpa only [empty_union,union_empty] using part_join c t v

lemma pair_sum (e : Fin 4 ↪ α) (H : CubeFamily α) (p q : Fin 4) :
    2 * amount e H (fun B => gap B p q) = bias H (e p) + bias H (e q) := by
  unfold amount
  simp_rw [mul_sum,← charge_pair,sum_add_distrib,bias_sum]

lemma exclude_pair (c : Joined H) (u : Deficit e H k) (k0 : 0 < k) (p q : Fin 4) :
    ({p,q} : Row) ∉ part e H ∅ := by
  intro a
  have v : 0 ≤ amount e H (fun B => gap B p q) := by
    refine sum_nonneg fun Z _ => gap_nonnegative fun X x => ?_
    simpa only [union_empty] using part_join c (mem_inter.mp x).1 a
  have i := u p
  have j := u q
  have d := pair_sum e H p q
  omega

theorem internal (c : Joined H) (s : rename e core ⊆ H) (u : Deficit e H k) (k0 : 0 < k) :
    part e H ∅ = core := by
  have n : ∃ Z ∈ tags e H, total (part e H Z) < 0 := by
    by_contra! h
    have a : 0 ≤ amount e H total := sum_nonneg h
    have z := (deficits u).2
    omega
  obtain ⟨Z,_,z⟩ := n
  have t := total_deficit (part_stable c s Z) z
  have w : ∅ ∈ part e H Z ∧ part e H Z ⊆ wingL ∪ wingR := by
    rcases t with v|v <;> rw [v] <;> decide
  have r := (part_below c w.1).trans w.2
  refine Subset.antisymm ?_ (base_in s)
  intro T h
  rcases (show ∀ T ∈ wingL ∪ wingR, T ∈ core ∨ ∃ p q : Fin 4, T = {p,q}
    by decide) _ (r h) with d|⟨p,q,rfl⟩
  · exact d
  exact (exclude_pair c u k0 p q h).elim


end Frankl.TwoTriples
