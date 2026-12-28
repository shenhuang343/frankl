module

public import Frankl.BinaryVariance

/-!
# Integer bounds by the number of generators and the up-closure
-/

@[expose] public section
namespace Frankl.ClassAverage
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma omitted_line (n j r : ℕ) (s : j ≤ 2^n) (p : 0 < j) :
    omissions j + r + 1 ≤ (n:ℝ) + j*2^r/2^n := by
  have v : (2*(Frankl.F j:ℝ) + (r+1:ℝ)*j)*2^n ≤ n*j*2^n+(j:ℝ)*j*2^r := by
    exact_mod_cast binary_line n j r s p
  unfold omissions
  have q : (0:ℝ) < j := by exact_mod_cast p
  field_simp
  linarith only [v]

theorem total_omitted (a : A ⊆ V.powerset) (r : ℕ) :
    (∑ X ∈ A, omissions #(gens A X)) + #A*r + (#A:ℝ) ≤
      (#A:ℝ)*#V + #(domain A)*2^r/2^#V := by
  have z (X : Finset α) (x : X ∈ A) : #(gens A X) ≤ 2^#V := by
    rw [← card_powerset]
    exact card_le_card fun _ h =>
      mem_powerset.mpr ((mem_gens.mp h).1.trans (mem_powerset.mp (a x)))
  have y := sum_le_sum (s:=A) fun X x => omitted_line #V _ r (z X x) (gen_pos A X)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div,← sum_mul,
    ← Nat.cast_sum,volume] at y
  exact y

variable {k q : ℕ}

theorem linear (p : P ⊆ V.powerset) (c : Joined P)
    (s : Expansion #V #(cone V P) k) (r : ℕ) :
    (#P:ℝ)*(k+r+1) ≤ 2*mass P + #(cone V P)*2^r/2^#V := by
  have u := total_omitted (dual_cube V P) r
  rw [dual_size p,opposite p c] at u
  linarith only [u,aggregate p c s]

theorem integer_line (p : P ⊆ V.powerset) (c : Joined P)
    (s : 3*#(cone V P) ≤ 2^#V) (limit : q*#(cone V P) ≤ #P*2^#V) (r : ℕ) :
    #P * (r+3) * q ≤ 2*(∑ X ∈ P, #X)*q + #P*2^r := by
  have u := linear p c (small_levels s) r
  have z := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) q)
  have h : (q:ℝ)*#(cone V P) ≤ #P*2^#V := by exact_mod_cast limit
  have g : (#(cone V P):ℝ)*2^r/2^#V*q ≤ #P*2^r := by
    field_simp
    linarith only [h]
  push_cast at z
  have f : (#P:ℝ)*(r+3:ℝ)*q ≤ 2*mass P*q+#P*2^r := by linarith only [z,g]
  unfold mass at f
  exact_mod_cast f

/-- The cost of the upper face including the column we removed. -/
theorem split_line (a : A ⊆ V.powerset) (p : P ⊆ V.powerset) (h : Stable A P)
    (small : 3*#(cone V P) ≤ 2^#V) (r : ℕ) :
    #P*(r+5)*max #A (3*#P) ≤
      2*((∑ X ∈ P, #X)+#P)*max #A (3*#P) + #P*2^r := by
  have t : max #A (3*#P) * #(cone V P) ≤ #P*2^#V := by
    rcases le_total #A (3*#P) with x|x
    · rw [max_eq_right x,mul_comm 3 #P,mul_assoc]
      exact Nat.mul_le_mul_left _ small
    rw [max_eq_left x]
    exact UnionImage.stable h a p
  nlinarith only [integer_line p h.1 small t r]


end Frankl.ClassAverage
