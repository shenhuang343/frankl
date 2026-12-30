module

public import Frankl.PairNodes

/-!
# Supporting lines and interpolation of the grid
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}

noncomputable def gap (i : ℕ) : ℝ := (node (i+1):ℝ) - node i
noncomputable def chord (i : ℕ) (x : ℝ) : ℝ := node i + gap i * (x-i)

lemma slope {i j : ℕ} (o : i ≤ j) (u : j < 64) : gap i ≤ gap j := by
  induction j, o using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    have v := differences (j:=j) (by omega)
    have p : 2*(node (j+1):ℝ) ≤ node j + (node (j+2):ℝ) := by exact_mod_cast v
    apply (ih (by omega)).trans
    unfold gap
    linarith only [p]

lemma under {i j : ℕ} (h : i < 64) (u : j ≤ 64) : chord i j ≤ node j := by
  rcases le_total i j with a|a
  · induction j, a using Nat.le_induction with
    | base => simp [chord]
    | succ j hj ih =>
      have p := slope hj (by omega)
      unfold gap at p
      have b := ih (by omega)
      unfold chord gap at *
      push_cast
      linarith only [b,p]
  clear u
  induction a using Nat.decreasingInduction with
  | self => simp [chord]
  | of_succ j hj ih =>
    have p := slope (show j ≤ i by omega) h
    unfold chord gap at *
    push_cast at ih
    linarith only [ih,p]

lemma through (i : ℕ) (t : ℝ) :
    chord i ((i:ℝ)+t) = (1-t)*node i+t*node (i+1) := by
  unfold chord gap
  ring

lemma support_line {i j : ℕ} (h : i < 64) (u : j < 64) (l : (j:ℝ) ≤ x)
    (v : x ≤ j + (1:ℝ)) : chord i x ≤ chord j x := by
  have a := mul_le_mul_of_nonneg_left (under (j:=j) h u.le)
    (sub_nonneg.mpr v)
  have b := mul_le_mul_of_nonneg_left (under (j:=j+1) h u) (sub_nonneg.mpr l)
  unfold chord gap at *
  push_cast at b
  linarith only [a,b]

end Frankl.PairGrid
