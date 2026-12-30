module

public import Frankl.PairChords

/-!
# Linear interpolation on the normalized grid
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}

noncomputable def cell (x : ℝ) : ℕ := min ⌊x⌋₊ 63
noncomputable def graph (x : ℝ) : ℝ := chord (cell x) x
noncomputable def energy (x : ℝ) : ℝ := graph (64*x)/4096 - 40*x^2

lemma fits (a : 0 ≤ x) (b : x ≤ 64) :
    cell x < 64 ∧ (cell x:ℝ) ≤ x ∧ x ≤ (cell x:ℝ)+1 := by
  unfold cell
  refine ⟨by omega,?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr (min_le_left ..)) (Nat.floor_le a)
  rcases le_total ⌊x⌋₊ 63 with h|h
  · rw [min_eq_left h]
    exact (Nat.lt_floor_add_one x).le
  rw [min_eq_right h]
  norm_num
  exact b

lemma on_cell {i : ℕ} (h : i < 64) (l : (i:ℝ) ≤ x) (u : x ≤ (i:ℝ)+1) :
    graph x = chord i x := by
  have hi : (i:ℝ) ≤ 63 := by exact_mod_cast (show i ≤ 63 by omega)
  obtain ⟨a,b,c⟩ := fits (by exact le_trans (by positivity) l) (by linarith only [hi,u])
  exact le_antisymm (support_line a h l u) (support_line h a b c)

lemma zero : energy 0 = 0 := by
  have e : node 0 = 0 := by decide +kernel
  rw [energy,mul_zero,on_cell (i:=0) (by decide) (by norm_num) (by norm_num)]
  norm_num [chord,e]

lemma one : energy 1 = 0 := by
  have e : node 64 = 163840 := by decide +kernel
  rw [energy,mul_one,on_cell (i:=63) (by decide) (by norm_num) (by norm_num)]
  norm_num [chord,gap,e]

lemma flip_index {i j : ℕ} (h : i+j=64) :
    (node j:ℝ) + 40*(i:ℝ)^2 = node i + 40*(j:ℝ)^2 := by
  have e := opposite (i:=i) (by omega)
  rw [show 64-i=j by omega] at e
  exact_mod_cast e

lemma flip_segment {i j : ℕ} (s : i+j=63) :
    chord j (64-x) - 40*(64-x)^2 = chord i x - 40*x^2 := by
  have a := flip_index (i:=i) (j:=j+1) (by omega)
  have b := flip_index (i:=i+1) (j:=j) (by omega)
  have c : (j:ℝ) = 63-i := by
    have w : (i:ℝ)+j=63 := by exact_mod_cast s
    linarith only [w]
  unfold chord gap
  push_cast at a b
  rw [c] at a b ⊢
  linear_combination (1-x+i)*a + (x-i)*b

lemma symmetric (l : 0 ≤ x) (u : x ≤ 1) : energy (1-x) = energy x := by
  obtain ⟨h,a,b⟩ := fits (x:=64*x) (by linarith only [l]) (by linarith only [u])
  let i := cell (64*x)
  let j := 63-i
  have s : i+j=63 := by unfold j i; omega
  have c : (cell (64*x):ℝ)+j=63 := by exact_mod_cast s
  rw [energy,energy,on_cell (i:=j) (by omega) (by linarith only [b,c]) (by linarith only [a,c]),
    show 64*(1-x)=64-64*x by ring]
  unfold graph
  linarith only [flip_segment (x:=64*x) s]

end Frankl.PairGrid
