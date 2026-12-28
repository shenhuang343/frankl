module

public import Frankl.GeneratorSum

/-!
# A relative mean size estimate using the shadow and its edge expansion
-/

@[expose] public section
namespace Frankl.ClassAverage
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma tangent (j n q : ℕ) (h : 0 < j) (p : 0 < q) :
    omissions j * log 2 + log q ≤ (n:ℝ)*log 2 + q*j/2^n - 1 := by
  have u := log_le_sub_one_of_pos (by positivity : (0:ℝ) < q*j/2^n)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow] at u
  have v : omissions j * log 2 ≤ log j := by
    rw [omissions,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < j)).mpr
    rw [mul_comm (log _)]
    exact log_profile j
  linarith only [u,v]

variable {k q : ℕ}

theorem estimate (p : P ⊆ V.powerset) (c : Joined P)
    (s : Expansion #V #(cone V P) k) (qp : 0 < q)
    (limit : q * #(cone V P) ≤ #P * 2^#V) :
    (#P:ℝ) * (lg q + k) ≤ 2*mass P := by
  have e : (q:ℝ) * (∑ X ∈ dual V P, (#(gens (dual V P) X):ℝ)) ≤ #P*2^#V := by
    rw [← Nat.cast_sum,volume,opposite p c]
    exact_mod_cast limit
  have g := sum_le_sum (s:=dual V P) (fun X _ =>
    tangent _ #V q (gen_pos (dual V P) X) qp)
  simp only [sum_sub_distrib,sum_add_distrib, ← sum_mul, ← sum_div, ← mul_sum,
    sum_const, nsmul_eq_mul, dual_size p,mul_one] at g
  have a := mul_le_mul_of_nonneg_right (aggregate p c s) ln.le
  have t := (div_le_iff₀ (by positivity : (0:ℝ) < 2^#V)).mpr e
  unfold lg
  field_simp
  linarith only [g,a,t]

theorem one_third (p : P ⊆ V.powerset) (c : Joined P)
    (s : 3*#(cone V P) ≤ 2^#V) (qp : 0 < q)
    (limit : q * #(cone V P) ≤ #P * 2^#V) :
    (#P:ℝ) * (lg q + 2) ≤ 2*mass P := by
  simpa using estimate p c (small_levels s) qp limit

theorem direct (p : P ⊆ V.powerset) (c : Joined P)
    (s : 3*#(cone V P) ≤ 2^#V) (pos : 0 < #P) :
    (#P:ℝ) * (lg #P / 2 + 1 + lg 3 / 2) ≤ mass P := by
  have v : 3*#P*#(cone V P) ≤ #P*2^#V := by
    rw [mul_comm 3 #P,mul_assoc]
    exact Nat.mul_le_mul_left _ s
  have a := ClassAverage.one_third p c s (by omega) v
  push_cast at a
  rw [log_prod (by norm_num) (by positivity)] at a
  linarith only [a]


end Frankl.ClassAverage
