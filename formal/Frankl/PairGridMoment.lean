module

public import Frankl.PairIntegerCase

/-!
# Rescaling the quadratic boundary test to integer counts
-/

@[expose] public section
namespace Frankl.PairEnumeration
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {k n c l j v q d r : ℕ}
variable {x y t s b h L T : ℝ} {D E : CubeFamily α} {f : α → ℝ}

lemma moment_scaled (p : 0 < T) (a : 0 ≤ s) (w : s*T ≤ q)
    (h : moment x s ≤ y*s) (l : 0 ≤ y) (u : x*T = k) (r : y*T = d) :
    45*(k:ℝ)*(T-k) ≤ (9*T+q+30*d)*q := by
  have b : s ≤ q/T := (le_div_iff₀ p).mpr w
  have z := (moment_mono (u:=x) a b).trans (h.trans (mul_le_mul_of_nonneg_left b l))
  rw [(eq_div_iff p.ne').mpr u,(eq_div_iff p.ne').mpr r] at z
  unfold moment at z
  field_simp at z
  linarith only [z]

lemma counts_moment (a : 0 ≤ s) (w : s*2^n < q)
    (h : moment x s ≤ y*s) (l : 0 ≤ y) (u : x*2^n = k) (r : y*2^n = d) (g : k ≤ 2^n) :
    45*k*(2^n-k) ≤ (9*2^n+q+30*d)*q := by
  have v := moment_scaled (by positivity) a w.le h l u r
  have e : 45*(k:ℝ)*(↑(2^n-k:ℕ)) ≤ (9*2^n+q+30*d)*q := by
    rw [Nat.cast_sub g]
    push_cast
    exact v
  exact_mod_cast e


end Frankl.PairEnumeration
