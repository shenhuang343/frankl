module

public import Frankl.PairThreePartCost

/-!
# Summing the penalties on the six small sections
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

lemma cube_sum_size (S : Finset α) :
    2*∑ X ∈ S.powerset, (#X:ℝ) = #S*(2:ℝ)^#S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S o ih =>
    have b : ∑ X ∈ S.powerset, (#(insert i X):ℝ) =
        ∑ X ∈ S.powerset, ((#X:ℝ)+1) := by
      apply sum_congr rfl
      intro X hx
      rw [card_insert_of_notMem (show i ∉ X from fun h => o (mem_powerset.mp hx h))]
      push_cast
      rfl
    rw [sum_powerset_insert o,b,sum_add_distrib,sum_const,nsmul_eq_mul,
      card_powerset,card_insert_of_notMem o,pow_succ]
    push_cast
    linarith only [ih]

lemma triple_coefficient (h : #S = 3) (m : ℝ) :
    ∑ X ∈ S.powerset, (50*(#X:ℝ)-117)*m = -336*m := by
  have b := cube_sum_size S
  rw [h] at b
  rw [← sum_mul,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_powerset,h]
  norm_num at b ⊢
  linarith only [congrArg (· * m) b]

lemma sum_patterns (h : #S = 3) (hi : i ∈ S) (m₀ : 0 ≤ m)
    (F : Finset α → ℝ) (e : F ∅ ≤ 24) (d : F {i} ≤ 66*r)
    (k : ∀ X ⊆ S, X ≠ ∅ → X ≠ {i} → F X ≤ (50*(#X:ℝ)-117)*m) :
    ∑ X ∈ S.powerset, F X ≤ 24+66*r := by
  have g : {i} ∈ S.powerset := mem_powerset.mpr (singleton_subset_iff.mpr hi)
  calc
    _ ≤ ∑ X ∈ S.powerset, ((50*(#X:ℝ)-117)*m +
        (if X = ∅ then 24+117*m else 0) + (if X = {i} then 66*r+67*m else 0)) := by
      refine sum_le_sum fun X hx => ?_
      by_cases a : X = ∅
      · subst X
        simp [Ne.symm (singleton_nonempty i).ne_empty]
        linarith only [e]
      by_cases b : X = {i}
      · subst X
        simp
        linarith only [d]
      simpa only [ite_eq_right a,ite_eq_right b,add_zero] using k X (mem_powerset.mp hx) a b
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,triple_coefficient h]
      simp only [sum_ite_eq',g,mem_powerset.mpr (empty_subset S),ite_true]
      linarith only [m₀]


end Frankl.PairThree
