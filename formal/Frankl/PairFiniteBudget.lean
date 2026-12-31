module

public import Frankl.PairFiniteScale

/-!
# A strict upper bound for the residual boundary
-/

@[expose] public section
namespace Frankl.PairFinite
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

lemma r_pos (k : ℕ) : 0 < (PairEnumeration.rate k:ℝ) := by
  unfold PairEnumeration.rate
  split_ifs <;> norm_num

lemma budget_size (k : ℕ) (h : c₀ ≤ 3) :
    (750-(fixedRate k:ℝ)*c₀)*k ≤ (PairEnumeration.rate k:ℝ)*budget c₀ k := by
  have a : fixedRate k ≤ 250 := by unfold fixedRate; split <;> decide
  have b : fixedRate k*c₀ ≤ 750 := by
    exact le_trans (Nat.mul_le_mul a h) (by decide)
  have x := (Nat.cast_le (α:=ℝ)).mpr (budget_ge c₀ k)
  rw [Nat.cast_mul,Nat.cast_sub b] at x
  push_cast at x
  exact x

lemma boundary_budget (h : c₀ ≤ 3) (p : (PairEnumeration.rate k:ℝ)/10*s <
    (75-(c₀:ℝ)*((fixedRate k:ℝ)/10))*u)
    (a : u*2^(9-c₀) = k) : s*2^(9-c₀) < budget c₀ k := by
  apply lt_of_mul_lt_mul_left _ (r_pos k).le
  apply lt_of_lt_of_le _ (budget_size k h)
  rw [← a]
  linarith only [mul_lt_mul_of_pos_right p (show (0:ℝ) < 2^(9-c₀) by positivity)]

lemma Case.budget (w : Case V A f D U) (x : lack V D*512 = k) :
    rim U (face₀ U D)*2^(9-#(V \ U)) < PairEnumeration.budget #(V \ U) k := by
  have t := w.support.cut w.cut
  have b : (#(V \ U):ℝ)*((fixedRate k:ℝ)/10) ≤ ∑ j ∈ V \ U, f j := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hj => w.fixed_rates x hj
  have p := (lower_sum t (f:=f) (fun _ hi => w.rates x (w.support.sub hi))).trans_lt
    (w.residual w.support)
  exact boundary_budget w.few_fixed (p.trans_le (mul_le_mul_of_nonneg_right
    (sub_le_sub_left b _) (lack_bounds t.fit).1)) (w.scaled x)


end Frankl.PairFinite
