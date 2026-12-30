module

public import Frankl.PairCoordinate

/-!
# A convex comparison on every unit interval
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}

noncomputable def tax (x : ℝ) := 40*x^2-max (96*x+x^2) (64*x+2*x^2)
noncomputable def slack (k j : ℕ) : ℝ := 2*((node j:ℝ)-chord k j)

lemma tax_left (a : 0 ≤ x) (b : x ≤ 32) : tax x = 39*x^2-96*x := by
  rw [tax,max_eq_left]
  · ring
  linarith only [mul_nonneg a (sub_nonneg.mpr b)]

lemma tax_right (a : 32 ≤ x) : tax x = 38*x^2-64*x := by
  rw [tax,max_eq_right]
  · ring
  linarith only [mul_nonneg (show 0 ≤ x by linarith only [a]) (sub_nonneg.mpr a)]

lemma tax_step (l : 0 ≤ t) (u : t ≤ 1) (n : ℕ) :
    tax (n+t) ≤ (1-t)*tax n+t*tax ((n:ℝ)+1) := by
  have e := mul_nonneg l (sub_nonneg.mpr u)
  have z : (0:ℝ) ≤ n := by positivity
  by_cases k : n < 32
  · have b : (n:ℝ) ≤ 31 := by exact_mod_cast (show n ≤ 31 by omega)
    rw [tax_left (by linarith only [l,z]) (by linarith only [b,u]),
      tax_left z (by linarith only [b]),tax_left (by linarith only [z]) (by linarith only [b])]
    linarith only [e]
  have b : (32:ℝ) ≤ n := by exact_mod_cast (show 32 ≤ n by omega)
  rw [tax_right (by linarith only [b,l]),tax_right b,tax_right (by linarith only [b])]
  linarith only [e]

lemma on_grid {i j : ℕ} (a : i ≤ j) (b : j ≤ 64) (h : k < 64) :
    tax ((j:ℝ)-i) ≤ slack k i + slack k j := by
  let u := (i+j)/2
  let v := (i+j+1)/2
  have x : u+v = i+j := by unfold u v;omega
  have l := under (j:=u) h (by unfold u;omega)
  have r := under (j:=v) h (by unfold v;omega)
  have y : (u:ℝ)+v = (i:ℝ)+j := by exact_mod_cast x
  have e := grid a b
  unfold ordered at e
  have p : 2*((node u:ℝ)+node v) + 40*((↑(j-i) : ℝ))^2 ≤
      2*((node i:ℝ)+node j)+max (96*(↑(j-i):ℝ)+(↑(j-i):ℝ)^2)
        (64*(↑(j-i):ℝ)+2*(↑(j-i):ℝ)^2) := by exact_mod_cast e
  rw [Nat.cast_sub a] at p
  unfold slack chord tax at *
  linarith only [l,r,p,congrArg (gap k * ·) y]

end Frankl.PairGrid
