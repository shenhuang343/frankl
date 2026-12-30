module

public import Frankl.NearNeutral

/-!
# Two nonnegative integer remainders for a section
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

def central (B : Cells) : ℤ := if centre B < 0 then 1 else 0
def countL (B : Cells) : ℤ := if B = wingL then 1 else 0
def countR (B : Cells) : ℤ := if B = wingR then 1 else 0
def slack (B : Cells) := total B + countL B + countR B
def extra (B : Cells) := centre B + central B - 2*(countL B + countR B)
def error (B : Cells) := skew B - 3*(countL B - countR B)

lemma wing_zero (t : total B < 0) (c : Stable core B) :
    cost B = 0 ∧ slack B = 0 ∧ extra B = 0 ∧ error B = 0 := by
  rcases total_deficit c t with rfl|rfl <;> decide +kernel

lemma not_wing (t : 0 ≤ total B) : countL B = 0 ∧ countR B = 0 := by
  have a : B ≠ wingL := by rintro rfl;exact (show ¬ 0 ≤ total wingL by decide) t
  have b : B ≠ wingR := by rintro rfl;exact (show ¬ 0 ≤ total wingR by decide) t
  simp [countL,countR,a,b]

theorem remainders (c : Stable core B) :
    0 ≤ slack B ∧ 0 ≤ extra B ∧ 24*slack B + 8*extra B ≤ cost B := by
  by_cases t : total B < 0
  · obtain ⟨a,b,d,_⟩ := wing_zero t c
    omega
  obtain ⟨a,b⟩ := not_wing (le_of_not_gt t)
  unfold slack extra cost central
  have y := card_le_card (show B ∩ high 0 1 ⊆ B from inter_subset_left)
  have h : centre B ≤ (#B:ℤ) := by unfold centre gap;omega
  split
  next u =>
    obtain ⟨n,f,_⟩ := central_deficit c u
    have s := card_le_card f
    rw [centre_rows.1] at s
    omega
  omega

theorem control_error (c : Stable core B) (s : slack B = 0) :
    -3*extra B ≤ error B ∧ error B ≤ 3*extra B := by
  by_cases t : total B < 0
  · obtain ⟨_,_,a,b⟩ := wing_zero t c
    omega
  obtain ⟨a,b⟩ := not_wing (le_of_not_gt t)
  unfold slack at s
  have y : total B = 0 := by omega
  have v := (remainders c).2.1
  unfold error
  by_cases n : centre B ≤ 0
  · have h := neutral_skew c y n
    omega
  have f : B.Nonempty := by
    by_contra! q
    rw [q] at n
    exact n (by decide)
  have j := skew_small (force_required c (on_axis c f y))
  unfold extra central
  split <;> omega


end Frankl.NearOverlap
