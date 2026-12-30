module

public import Frankl.PairSegmentCost

/-!
# A dimension-uniform series of non-complete prescriptions over a pair
-/

@[expose] public section
namespace Frankl.PairCore
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}

lemma end_size {D : CubeFamily ℕ} (h : 2 ≤ n) (b : k ≤ 2^n)
    (d : Segment n (2^n-k) D) :
    #(gate n (range n) (range 2) D) = 7*2^(n-2)-k := by
  have a := gate_size notMem_range_self (range_mono h) d.toCut
  rw [card_sdiff_of_subset (range_mono h),card_range,card_range,d.size] at a
  have e : 2^n = 2^(n-2)*4 := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_add,Nat.sub_add_cancel h]
  omega

theorem segment_obstruction (h : 2 ≤ n) (b : k ≤ 2^n) (w : 6*phi n k < 25*(k:ℤ)) :
    Bad (n+3) (7*2^(n-2)-k) := by
  obtain ⟨D,d⟩ := segment_exists n (2^n-k) (Nat.sub_le ..)
  have a : n+1 ∉ insert n (range n) := by simp
  have e : n+2 ∉ insert n (range n) := by simp
  have g : n+1 ≠ n+2 := by omega
  have t : #(range 2) = 2 := card_range _
  have z := gate_failure a e g notMem_range_self (range_mono h) t d.toCut (d.excludes h b w)
  have m := bad_of_together a e g (stack_fit n (touch_cut _ (range 2)).fit d.fit)
    (gate_closed n _ _ d.toCut) z
  rw [card_insert_of_notMem notMem_range_self,card_range] at m
  rw [← end_size h b d]
  exact m

lemma even_profile (n k : ℕ) : phi (n+1) (2*k) = 2*phi n k := by
  rw [phi,phi,Frankl.F_even]
  push_cast
  ring

lemma ones_profile (n : ℕ) : phi n 1 = n := by simp [phi]

lemma initial_failure (n : ℕ) : 6*phi (n+4) (2^n) < 25*((2^n:ℕ):ℤ) := by
  induction n with
  | zero => rw [pow_zero,ones_profile];norm_num
  | succ n ih =>
    rw [show n+1+4=n+4+1 by omega,pow_succ',even_profile]
    push_cast at *
    omega

theorem eleven_bad : Bad 11 432 := segment_obstruction (n:=8) (k:=16)
  (by decide) (by decide) (initial_failure 4)

lemma first_drop : phi 9 31 = 129 := by
  rw [phi]
  norm_num [Frankl.F]

theorem twelve_bad : Bad 12 865 := by
  apply segment_obstruction (n:=9) (k:=31) (by decide) (by decide)
  rw [first_drop]
  norm_num

end Frankl.PairCore
