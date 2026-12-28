module

public import Frankl.StopEvents

/-!
# Exit and rank inequalities from the stopping condition

Only the upper shadow counts are imposed on P. H must be closed under
unions, both internally and with P. Empty tails and empty H are allowed.
-/

@[expose] public section
noncomputable section
namespace Frankl.StopRanks
open Finset LocalWeights StoppedFibre RankBoundary StopEvents

variable {α : Type*} [DecidableEq α] {P H : CubeFamily α}
variable {V X : Finset α} {j : α}

lemma lost (h : H ⊆ V.powerset) (x : X ∈ H) (hj : j ∈ V) :
    Classes.loss (dual V H) (V \ X) j = if j ∈ RankBoundary.forced H X then 1 else 0 := by
  have g : Generates H (V \ X) X :=
    interpreted h x (mem_gens.mpr ⟨Subset.rfl,fun _ _ a => a⟩)
  have eq : (∃ Z ∈ dual V H, insert j (V \ X) ⊆ Z) ↔
      ∃ Y ∈ H, Disjoint (insert j (V \ X)) Y := by
    constructor
    · rintro ⟨Z,hz,sub⟩
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
      exact ⟨Y,hy,(subset_sdiff.mp sub).2⟩
    rintro ⟨Y,hy,d⟩
    exact ⟨V \ Y,mem_image_of_mem _ hy,subset_sdiff.mpr
      ⟨insert_subset_iff.mpr ⟨hj,sdiff_subset⟩,d⟩⟩
  simp only [Classes.loss,eq,RankBoundary.exits g,ite_not]

lemma losses (h : H ⊆ V.powerset) (x : X ∈ H) :
    ∑ j ∈ V, Classes.loss (dual V H) (V \ X) j = (#(RankBoundary.forced H X):ℝ) := by
  have sub : RankBoundary.forced H X ⊆ V := (filter_subset _ _).trans (mem_powerset.mp (h x))
  rw [sum_congr (rfl : V = V) (fun _ hj => lost h x hj),Classes.count_mem sub,mul_one]

lemma dual_bill (sub : X ⊆ V) : (#V:ℝ)-2*#(V \ X) = (bill V X:ℝ) := by
  have e : (#(V \ X):ℝ) + #X = #V := by exact_mod_cast card_sdiff_add_card_eq_card sub
  unfold bill
  push_cast
  linarith

/-- All forced coordinates, including every coordinate of each minimal row. -/
theorem boundary (s : Stops P V) : BoundaryTest P V := by
  intro H h st
  have t := Classes.balance (dual_closed V st.1) (records h st) (small s H) (dual_cube V H)
  unfold dual at t
  rw [sum_image (dual_inj h),sum_image (dual_inj h),
      show H.image (fun X => V \ X) = dual V H from rfl,
      sum_congr (rfl : H = H) (fun _ x => losses h x),
      sum_congr (rfl : H = H) (fun _ x => dual_bill (mem_powerset.mp (h x)))] at t
  exact_mod_cast t

theorem exit_sum (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H) :
    (∑ X ∈ H, (#(RankBoundary.forced H X) : ℤ)) ≤ ∑ X ∈ H, (2*(#X : ℤ)-#V) :=
  boundary s H h st

/-- Rank-tail mean comparison, after clearing the denominators. -/
theorem compare (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H)
    {k : ℕ} (hk : k ≤ #V) :
    ((k : ℤ)*↑(Nat.choose #V k))*(#(tail H k):ℤ) ≤
      (∑ l ∈ Icc k #V, (Nat.choose #V l:ℤ)) * ∑ X ∈ tail H k, (2*(#X:ℤ)-#V) :=
  boolean (boundary s) h st hk

theorem missing (s : Stops P V) (h : H ⊆ V.powerset) (st : Stable P H)
    (v : 2 ≤ #V) (top : V ∈ H) (no : ∅ ∉ H) :
    2 ≤ ∑ X ∈ H, (2*(#X:ℤ)-#V) :=
  (missing_empty v top no).trans (exit_sum s h st)

end Frankl.StopRanks
