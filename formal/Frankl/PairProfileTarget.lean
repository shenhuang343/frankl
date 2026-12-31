module

public import Frankl.PairProfileSum

/-!
# The bound at every dyadic point up to the first strict crossing
-/

@[expose] public section
namespace Frankl.PairThree
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma shrink_profile (a : Admissible h s) :
    Admissible (h/4) ((s+2*h)/4) := by
  obtain ⟨n,k,e,x,y⟩ := a
  refine ⟨n+1+1,k,by rw [pow_succ,pow_succ]; omega,?_,?_⟩
  · rw [pow_succ,pow_succ]
    linarith only [x]
  rw [pow_succ,pow_succ,climb,climb]
  push_cast
  linarith only [x,y]

theorem below_crossing (a : Admissible t s) (e : t ≤ 7/4-2*target) :
    100*t ≤ 24*s := by
  obtain ⟨n,k,_,x,y⟩ := a
  have l := (strictly_inside n).1
  unfold lo at l
  have b : t/2 < (first n:ℝ)/(2*2^n) := by linarith only [l,e]
  rw [lt_div_iff₀ (by positivity)] at b
  have z : (k:ℝ) < first n := by linarith only [b,x]
  have w : 25*(k:ℝ) ≤ 6*(phi n k:ℝ) := by exact_mod_cast first_least (Nat.cast_lt.mp z)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^n by positivity)
  linarith only [y,x,w]

lemma Chosen.crossing (c : Chosen V A f D U i E) (a : Reached V A) :
    100*lack (V.erase i) E ≤ 24*rim (V.erase i) E+6*edge U D+37*hole U D := by
  have h := subtract_profile c.tight.profile (shrink_profile c.profile)
    (by linarith only [c.side_low,c.tiny])
  linarith only [below_crossing h (c.near_limit a)]

theorem Chosen.impossible (c : Chosen V A f D U i E) (a : Reached V A) : False := by
  linarith only [c.gap_cost,c.paid,c.crossing a,c.edge_seven,c.cost c.high_floor,c.positive_gap]


end Frankl.PairThree
