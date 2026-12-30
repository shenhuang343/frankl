module

public import Frankl.PairIntegral

/-!
# Rounding two endpoints with one common threshold
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}

noncomputable def blend (k i : ℕ) (r : ℝ) :=
  (1-r)*slack k i + r*slack k (i+1)

lemma round_up {i j : ℕ} (a : i ≤ j) (b : j < 64) (h : k < 64)
    (l : 0 ≤ r) (m : r ≤ s) (u : s ≤ 1) :
    tax ((j:ℝ)+s-(i+r)) ≤ blend k i r + blend k j s := by
  have v := tax_step (sub_nonneg.mpr m) (by linarith only [u,l]) (j-i)
  rw [Nat.cast_sub a] at v
  have e := mul_le_mul_of_nonneg_left (on_grid a b.le h) (sub_nonneg.mpr u)
  have f := mul_le_mul_of_nonneg_left (on_grid (Nat.le_succ_of_le a) b h) (sub_nonneg.mpr m)
  have g := mul_le_mul_of_nonneg_left (on_grid (Nat.succ_le_succ a) b h) l
  rw [Nat.cast_add_one,show (j:ℝ)+1-i=j-i+1 by ring] at f
  rw [Nat.cast_add_one,Nat.cast_add_one,add_sub_add_right_eq_sub] at g
  rw [show (j:ℝ)+s-(i+r)=(j:ℝ)-i+(s-r) by ring]
  unfold blend
  linarith only [v,e,f,g]

lemma round_down {i j : ℕ} (a : i < j) (b : j < 64) (h : k < 64)
    (l : 0 ≤ s) (m : s ≤ r) (u : r ≤ 1) :
    tax ((j:ℝ)+s-(i+r)) ≤ blend k i r + blend k j s := by
  have v := tax_step (t:=1-r+s) (by linarith only [l,u]) (by linarith only [m]) (j-(i+1))
  rw [Nat.cast_sub a,Nat.cast_add_one,show (j:ℝ)-(i+1)+1=j-i by ring] at v
  have e := mul_le_mul_of_nonneg_left (on_grid a.le b.le h) (sub_nonneg.mpr u)
  have f := mul_le_mul_of_nonneg_left (on_grid (Nat.succ_le_of_lt a) b.le h) (sub_nonneg.mpr m)
  have g := mul_le_mul_of_nonneg_left (on_grid (Nat.succ_le_succ a.le) b h) l
  rw [Nat.cast_add_one] at f
  rw [Nat.cast_add_one,Nat.cast_add_one,add_sub_add_right_eq_sub] at g
  rw [show (j:ℝ)+s-(i+r)=(j:ℝ)-(i+1)+(1-r+s) by ring]
  unfold blend
  linarith only [v,e,f,g]

lemma blend_value {i : ℕ} (h : i < 64) (a : (i:ℝ) ≤ x) (b : x ≤ (i:ℝ)+1) (k : ℕ) :
    blend k i (x-i) = 2*(graph x-chord k x) := by
  rw [on_cell h a b]
  unfold blend slack chord gap
  push_cast
  ring

lemma round_both (a : 0 ≤ x) (b : y ≤ 64) (o : x ≤ y) (h : k < 64) :
    tax (y-x) ≤ 2*(graph x-chord k x) + 2*(graph y-chord k y) := by
  obtain ⟨i,c,d⟩ := fits a (o.trans b)
  obtain ⟨j,e,f⟩ := fits (a.trans o) b
  have g : cell x ≤ cell y := min_le_min (Nat.floor_mono o) le_rfl
  rw [← blend_value i c d k,← blend_value j e f k]
  rcases le_or_gt (x-cell x) (y-cell y) with m|m
  · have v := round_up g j h (sub_nonneg.mpr c) m (by linarith only [f])
    simpa only [add_sub_cancel] using v
  have t : cell x < cell y := g.lt_of_ne (by
    intro z
    rw [z] at m
    linarith only [o,m])
  have v := round_down t j h (sub_nonneg.mpr e) m.le (by linarith only [d])
  simpa only [add_sub_cancel] using v

end Frankl.PairGrid
