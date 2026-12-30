module

public import Frankl.OverlapFull

/-!
# The sharp lower bound for a prescribed four-row intersection
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

def others (e : Fin 4 ↪ α) (H : CubeFamily α) (Z : Finset α) :=
  ((tags e H).erase ∅).erase Z

lemma mem_others : X ∈ others e H Z ↔ X ≠ Z ∧ X ≠ ∅ ∧ X ∈ tags e H := by
  simp only [others,mem_erase]

lemma split_amount (a : part e H ∅ = core) (p : part e H Z = cube) (f : Cells → ℤ) :
    amount e H f = (∑ X ∈ others e H Z, f (part e H X)) + f cube + f core := by
  have v := mem_erase.mpr ⟨cube_nonempty a p,cube_active p⟩
  unfold amount
  rw [← sum_erase_add _ _ (active_base (exact_in a)),← sum_erase_add _ _ v,p,a]
  rfl

theorem weighted_bound (c : Joined H) (a : part e H ∅ = core) (u : Deficit e H k) :
    82 ≤ amount e H cost := by
  obtain ⟨Z,_,_,p⟩ := forced_cube c a u
  rw [split_amount a p,all_rows.2.2.2,core_rows.2.2.2]
  have v : 0 ≤ ∑ X ∈ others e H Z, cost (part e H X) :=
    sum_nonneg fun _ _ => (cost_classification (part_stable c (exact_in a) _)).1
  omega

theorem lower (c : Joined H) (a : part e H ∅ = core) (u : Deficit e H k) :
    82 + 55*k ≤ #H := by
  have z := weighted_bound c a u
  rw [cost_sum] at z
  obtain ⟨v,w⟩ := deficits u
  omega

theorem weighted_counts (c : Joined H) (a : part e H ∅ = core) (u : Deficit e H k) :
    54 * #H + 82 ≤ 31 * (#(H.filter (e 0 ∈ ·)) + #(H.filter (e 1 ∈ ·))) +
      24 * (#(H.filter (e 2 ∈ ·)) + #(H.filter (e 3 ∈ ·))) := by
  have z := weighted_bound c a u
  rw [cost_sum] at z
  have i := centre_sum e H
  have j := total_sum e H
  unfold bias at i j
  omega

theorem tight (c : Joined H) (a : part e H ∅ = core) (u : Deficit e H k)
    (h : #H = 82 + 55*k) : amount e H cost = 82 ∧ amount e H centre = -(k:ℤ) ∧
    amount e H total = -2*(k:ℤ) ∧ ∀ t, bias H (e t) = -(k:ℤ) := by
  have z := weighted_bound c a u
  have s := cost_sum e H
  obtain ⟨v,w⟩ := deficits u
  have i := centre_sum e H
  have j := total_sum e H
  have d := u 0
  have f := u 1
  have g := u 2
  have l := u 3
  refine ⟨by omega,by omega,by omega,?_⟩
  intro t
  rcases (show ∀ t : Fin 4, t=0 ∨ t=1 ∨ t=2 ∨ t=3 by decide) t with
    rfl|rfl|rfl|rfl <;> omega


end Frankl.TwoTriples
