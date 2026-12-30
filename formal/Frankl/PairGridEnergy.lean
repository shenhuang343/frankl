module

public import Frankl.PairRounding

/-!
# The averaging inequality for boundary plus squared imbalances
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}

lemma round_graph (a : 0 ≤ x) (b : y ≤ 64) (o : x ≤ y) :
    tax (y-x) ≤ 2*(graph x+graph y-2*graph ((x+y)/2)) := by
  let k := cell ((x+y)/2)
  have e := round_both a b o (k:=k) (by unfold k cell;omega)
  have m : 2*graph ((x+y)/2) = chord k x + chord k y := by
    unfold graph k chord
    ring
  linarith only [m,e]

noncomputable def cost (d : ℝ) := max (3*d/4+d^2) (d/2+2*d^2)

lemma tax_cost (d : ℝ) : tax (128*d) = 128^2*(40*d^2-cost d) := by
  unfold tax cost
  rw [mul_sub,mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 128^2 by positivity)]
  congr 1
  · ring
  congr 1 <;> ring

theorem energy_step (a : 0 ≤ x) (b : y ≤ 1) (o : x ≤ y) :
    energy ((x+y)/2) ≤ (energy x + energy y)/2 + cost ((y-x)/2) := by
  have e := round_graph (x:=64*x) (y:=64*y) (by linarith only [a])
    (by linarith only [b]) (by linarith only [o])
  rw [show 64*y-64*x=128*((y-x)/2) by ring,tax_cost,
    show (64*x+64*y)/2=64*((x+y)/2) by ring] at e
  unfold energy
  linarith only [e]

lemma early {i : ℕ} (h : i < 8) (l : (i:ℝ) ≤ x) (u : x ≤ (i:ℝ)+1) :
    248*x+36*x^2 ≤ graph x := by
  have m (j : ℕ) (a : j ≤ 8) : 248*(j:ℝ)+36*(j:ℝ)^2 ≤ node j := by
    exact_mod_cast value_small a
  have a := mul_le_mul_of_nonneg_left (m i h.le) (sub_nonneg.mpr u)
  have b := mul_le_mul_of_nonneg_left (m (i+1) h) (sub_nonneg.mpr l)
  rw [on_cell (i:=i) (by omega) l u]
  unfold chord gap
  push_cast at b
  linarith only [a,b,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]

lemma initial (l : 0 ≤ x) (u : x ≤ 1/8) : 31*x/8-4*x^2 ≤ energy x := by
  let i := min (cell (64*x)) 7
  obtain ⟨_,b,c⟩ := fits (x:=64*x) (by linarith only [l]) (by linarith only [u])
  have a : (i:ℝ) ≤ 64*x := le_trans (Nat.cast_le.mpr (min_le_left ..)) b
  have e : 64*x ≤ (i:ℝ) + 1 := by
    unfold i
    rcases le_total (cell (64*x)) 7 with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h]
    push_cast
    linarith only [u]
  unfold energy
  linarith only [early (by unfold i;omega) a e]

lemma following (l : 1/8 ≤ x) (u : x ≤ 9/64) :
    27/64+15/4*(x-1/8)-14*(x-1/8)^2 ≤ energy x := by
  have a : node 8 = 4288 := by decide +kernel
  have b : node (8+1) = 5194 := by decide +kernel
  have s : ((8:ℕ):ℝ) ≤ 64*x := by push_cast;linarith only [l]
  have t : 64*x ≤ ((8:ℕ):ℝ)+1 := by push_cast;linarith only [u]
  rw [energy,on_cell (by decide) s t,chord,gap,a,b]
  push_cast
  linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]

end Frankl.PairGrid
