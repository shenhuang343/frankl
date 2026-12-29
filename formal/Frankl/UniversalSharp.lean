module

public import Frankl.UniversalCriterion

/-!
# Sharpness of the bound in terms of the number of marked columns
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n x : ℕ}

lemma Universal.multiple (h : Universal V P n) (u : n ∣ x) : Universal V P x := by
  obtain ⟨k,rfl⟩ := u
  intro z a
  have t : Admissible P (fun i => (k:ℤ)*z i) := by
    intro i j m
    rw [← mul_add]
    exact mul_nonneg (by positivity) (a _ _ m)
  simpa only [Nat.cast_mul,mul_assoc] using h _ t

lemma all_but_one (_hi : i ∈ V) : Eligible V (V.erase i).powerset := by
  let P := (V.erase i).powerset
  have a : P ⊆ V.powerset := powerset_mono.mpr (erase_subset ..)
  have c : Joined P := (full_test P (V.erase i)).closed
  refine ⟨a,c,AtomFC.necessary c (inter_eq_left.mpr a) (fun j _ => ?_)⟩
  unfold P
  by_cases u : j ∈ V.erase i
  · have w := cube_zero u
    unfold bias at w
    omega
  have w := missed (show P ⊆ (V.erase i).powerset from Subset.rfl) u
  unfold bias P at w
  omega

lemma near_cube_divisor (hi : i ∈ V) (a : Universal V (V.erase i).powerset n) :
    2^(#V-1) ∣ n := by
  have u := pure_needed a
  have q : free V (V.erase i).powerset = V.erase i := by
    ext j
    simp [free,mem_erase]
  rw [rest,q] at u
  have e : V \ V.erase i = {i} := by
    ext j
    simp only [mem_sdiff,mem_erase,mem_singleton]
    grind
  simpa [e,pureScale,card_erase_of_mem hi] using u

/-- A common multiplier for every eligible family on a fixed marked set. -/
theorem all_families_iff [Infinite α] :
    (∀ P, Eligible V P → Universal V P n) ↔ 2^(#V-1) ∣ n := by
  refine ⟨fun a => ?_,fun t _ h => (uniform_power h).multiple t⟩
  rcases V.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  exact near_cube_divisor hi (a _ (all_but_one hi))


end Frankl.UniversalFC
