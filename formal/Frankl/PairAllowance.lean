module

public import Frankl.PairLargest

/-!
# Omissions at or near the limiting density
-/

@[expose] public section
namespace Frankl.PairOpt
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

noncomputable abbrev lack (V : Finset α) (D : CubeFamily α) :=
  1 - QuarterFC.level V D

noncomputable abbrev imbalance (V : Finset α) (D : CubeFamily α) (i : α) :=
  QuarterFC.direction V D i

omit [DecidableEq α] in
lemma lack_bounds (l : D ⊆ V.powerset) : 0 ≤ lack V D ∧ lack V D ≤ 1 :=
  ⟨sub_nonneg.mpr (level_between l).2,sub_le_self _ (level_between l).1⟩

omit [DecidableEq α] in
lemma lack_mono (V : Finset α) (l : D ⊆ E) : lack V E ≤ lack V D :=
  sub_le_sub_left (level_mono V l) _

omit [DecidableEq α] in
lemma lack_cube (V : Finset α) : lack V V.powerset = 0 := by
  rw [lack,level_cube,sub_self]

structure Enough (V : Finset α) (A : CubeFamily α) : Prop where
  fit : A ⊆ V.powerset
  bound : 865/1024 ≤ QuarterFC.level V A

structure Reached (V : Finset α) (A : CubeFamily α) : Prop where
  fit : A ⊆ V.powerset
  bound : target ≤ QuarterFC.level V A

omit [DecidableEq α] in
lemma Reached.enough (c : Reached V A) : Enough V A :=
  ⟨c.fit,by linarith only [c.bound,decimal.1]⟩

omit [DecidableEq α] in
lemma Enough.small (c : Enough V A) : lack V A ≤ 159/1024 := by
  unfold lack
  linarith only [c.bound]

omit [DecidableEq α] in
lemma Reached.omitted (c : Reached V A) : 2*lack V A ≤ 2*(1-target) := by
  unfold lack
  linarith only [c.bound]

lemma sections (a : A ⊆ V.powerset) (hi : i ∈ V) :
    lack (V.erase i) (face₀ (V.erase i) A) = lack V A + imbalance V A i ∧
    lack (V.erase i) (face₁ i (V.erase i) A) = lack V A - imbalance V A i := by
  unfold lack imbalance
  obtain ⟨l,h⟩ := own_level a hi
  rw [l,h]
  constructor <;> ring

lemma lower_total (a : A ⊆ V.powerset) (hi : i ∈ V) :
    missed V A i + lack (V.erase i) (face₀ (V.erase i) A) = 2*lack V A := by
  change lack (V.erase i) (face₁ i (V.erase i) A) + _ = _
  rw [(sections a hi).1,(sections a hi).2]
  ring

lemma Enough.capped (c : Enough V A) : Capped V A (159/512) := by
  intro i hi
  have h : 0 ≤ lack (V.erase i) (face₀ (V.erase i) A) := (lack_bounds (filter_subset ..)).1
  linarith only [lower_total c.fit hi,c.small,h]

lemma Enough.room (c : Enough V A) (a : A ⊆ D) (d : Cut V D) (hi : i ∈ V) :
    missed V A i + (lack V D + imbalance V D i) ≤ 2*lack V A := by
  rw [← (sections d.fit hi).1,← lower_total c.fit hi]
  exact add_le_add_right (lack_mono _ (low_face_mono _ a)) _

lemma Enough.le_cap (c : Enough V A) (a : A ⊆ D) (d : Cut V D) (hi : i ∈ V) :
    missed V A i ≤ 159/512-lack V D-imbalance V D i := by
  linarith only [c.room a d hi,c.small]

lemma Enough.cuts (c : Enough V A) (a : A ⊆ D) (d : Cut V D) (h : 159/512-lack V D ≤ b) :
    Capped V A b := by
  intro i hi
  exact (c.le_cap a d hi).trans ((sub_le_self _ (positive d.fit d.rises hi)).trans h)


end Frankl.PairOpt
