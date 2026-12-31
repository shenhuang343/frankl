module

public import Frankl.PairGridSplit

/-!
# A second largest direction on the lower section
-/

@[expose] public section
namespace Frankl.PairEnumeration
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {k n c l j v q d r : ℕ}
variable {x y t s b h L T : ℝ} {D E : CubeFamily α} {f : α → ℝ}

lemma lower_record (d : Cut V D) (m : Dominant V D i) (h : #V ≤ n+1+1)
    (g : Record V D i (n+1) k l q) (b : 0 < k) (u : k < 2^(n+1)) :
    ∃ j, 2*j ≤ k-l ∧ k-l-2*j ≤ k-2*l ∧
      pass n (k-l) j (rest (n+1) k l q) = true := by
  let T := V.erase i
  let R := face₀ T D
  have z : Cut T R := split_low d m.mem
  have a : #T ≤ n+1 := by
    dsimp [T]
    rw [card_erase_of_mem m.mem]
    omega
  have p : (0:ℝ) < 2^(n+1) := by positivity
  have t : 0 < lack T R := by
    apply pos_of_mul_pos_left _ p.le
    rw [show lack T R * 2^(n+1) = _ from g.lower]
    exact_mod_cast (show 0 < k-l by have := g.half; omega)
  have y : lack T R < 1 := by
    apply lt_of_mul_lt_mul_right _ p.le
    rw [show lack T R*2^(n+1) = _ from g.lower,one_mul]
    exact_mod_cast (show k-l < 2^(n+1) by omega)
  obtain ⟨j,v⟩ := dominant z t y
  obtain ⟨w,r⟩ := record z v a g.lower g.remaining
  refine ⟨w,r.half,?_,r.passes⟩
  have x : (↑(k-l-2*w:ℕ):ℝ) ≤ ↑(k-2*l:ℕ) := by
    rw [← r.entry,← g.entry,pow_succ (2:ℝ) (n+1)]
    linarith only [mul_le_mul_of_nonneg_right (m.lower d _ v.mem) p.le]
  exact_mod_cast x


end Frankl.PairEnumeration
