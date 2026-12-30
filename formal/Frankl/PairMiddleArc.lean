module

public import Frankl.PairLastArc

/-!
# A second lower envelope for the same energy grid
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma table_short {i : ℕ} (a : i ≤ 7) :
    (983:ℝ)*i+146*(i:ℝ)^2 ≤ 4*node i := by
  have e : allTo (fun i => decide (983*i+146*i^2 ≤ 4*node i)) 7 := by decide +kernel
  have h : 983*i+146*i^2 ≤ 4*node i := of_decide_eq_true (entry e a)
  exact_mod_cast h

lemma before_seven {i : ℕ} (h : i < 7) (l : (i:ℝ) ≤ x) (u : x ≤ (i:ℝ)+1) :
    983*x+146*x^2 ≤ 4*graph x := by
  have a := mul_le_mul_of_nonneg_left (table_short h.le) (sub_nonneg.mpr u)
  have b := mul_le_mul_of_nonneg_left (table_short (i:=i+1) h) (sub_nonneg.mpr l)
  rw [on_cell (i:=i) (by omega) l u]
  unfold chord gap
  push_cast at b
  linarith only [a,b,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]

theorem middle_bound (l : 0 ≤ x) (h : x ≤ 63/512) :
    (983/256-7*x/2)*x ≤ energy x := by
  rcases le_total x (7/64) with u|u
  · let i := min (cell (64*x)) 6
    obtain ⟨_,b,c⟩ := fits (x:=64*x) (by linarith only [l]) (by linarith only [u])
    have a : (i:ℝ) ≤ 64*x := le_trans (Nat.cast_le.mpr (min_le_left ..)) b
    have e : 64*x ≤ (i:ℝ) + 1 := by
      unfold i
      rcases le_total (cell (64*x)) 6 with k|k
      · rwa [min_eq_left k]
      rw [min_eq_right k]
      push_cast
      linarith only [u]
    unfold energy
    linarith only [before_seven (by unfold i;omega) a e]
  have a : node 7 = 3606 := by decide +kernel
  have b : node (7+1) = 4288 := by decide +kernel
  have s : ((7:ℕ):ℝ) ≤ 64*x := by push_cast;linarith only [u]
  have t : 64*x ≤ ((7:ℕ):ℝ)+1 := by push_cast;linarith only [h]
  rw [energy,on_cell (by decide) s t,chord,gap,a,b]
  push_cast
  linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h),h]

lemma middle_bill (l : 0 ≤ u) (h : u ≤ 63/512) (e : energy u ≤ s+T)
    (a : 1080/7*s ≤ x) (b : (555/4+160*u)*s+160*T ≤ x) : 540*u ≤ x := by
  rcases le_total s (7*u/2) with q|q
  · have z := mul_nonneg (show 0 ≤ 17/128-u by linarith only [h]) (sub_nonneg.mpr q)
    linarith only [middle_bound l h,e,b,z]
  linarith only [a,q]

end Frankl.PairLimit
