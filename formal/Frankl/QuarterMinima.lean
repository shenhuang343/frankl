module

public import Frankl.QuarterTest

/-!
# Sharp minima at cutoffs seven, eight and nine
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def seven : CubeFamily (Fin 5) :=
  {∅,{2,3,4},{1,3,4},{0,2,4},{1,2,3,4},{0,2,3,4},{0,1,2,3,4}}

def eight := insert ({0,1,3,4} : Finset (Fin 5)) seven

def nine := insert ({0,1,2,4} : Finset (Fin 5)) eight

lemma witness_reduces : Reduces nine := by
  let A : CubeFamily (Fin 5) := {∅}
  let V : Finset (Fin 5) := {3,4}
  let B : CubeFamily (Fin 5) := {{3,4}}
  let C : CubeFamily (Fin 5) := {{3,4},{2,3,4}}
  let D : CubeFamily (Fin 5) := {{2,4},{2,3,4},{1,3,4},{1,2,4},{1,2,3,4}}
  have a : Reduces A := by
    rw [usable]
    intro S s
    obtain ⟨i,t⟩ := s
    exact ⟨i,t,no_support (V:=∅) (by simp) (by simp [A]) S⟩
  have b : Reduces (stack 2 A B) := adjoin (V:=V)
    (by dsimp +zetaDelta only; decide +kernel) (by dsimp +zetaDelta only; decide +kernel)
    (by dsimp +zetaDelta only; decide +kernel) a (by dsimp +zetaDelta only; decide +kernel)
  have c : Reduces (stack 1 (stack 2 A B) C) := adjoin (V:=insert 2 V)
    (by dsimp +zetaDelta only; decide +kernel) (by dsimp +zetaDelta only; decide +kernel)
    (by dsimp +zetaDelta only; decide +kernel) b (by dsimp +zetaDelta only; decide +kernel)
  have d : Reduces (stack 0 (stack 1 (stack 2 A B) C) D) := adjoin (V:=insert 1 (insert 2 V))
    (by dsimp +zetaDelta only; decide +kernel) (by dsimp +zetaDelta only; decide +kernel)
    (by dsimp +zetaDelta only; decide +kernel) c (by dsimp +zetaDelta only; decide +kernel)
  rwa [show stack 0 (stack 1 (stack 2 A B) C) D = nine by dsimp +zetaDelta only; decide +kernel] at d

theorem examples :
    Joined seven ∧ Joined eight ∧ Joined nine ∧
    #seven = 7 ∧ #eight = 8 ∧ #nine = 9 ∧
    (∑ X ∈ seven, #X) = 22 ∧ (∑ X ∈ eight, #X) = 26 ∧ (∑ X ∈ nine, #X) = 30 := by
  unfold LocalWeights.Joined
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

lemma comparison : 22/7-lg 7/2 < 10/3-lg 9/2 ∧ 10/3-lg 9/2 < 7/4 := by
  have u : 14/5 ≤ lg 7 := by
    have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^14 ≤ 7^5)
    rw [log_pow,log_pow] at h
    push_cast at h
    exact (le_div_iff₀ ln).mpr (by linarith only [h])
  have v : 19/6 < lg 9 := by
    have h := log_lt_log (by positivity) (by norm_num : (2:ℝ)^19 < 9^6)
    rw [log_pow,log_pow] at h
    push_cast at h
    exact (lt_div_iff₀ ln).mpr (by linarith only [h])
  constructor <;> linarith only [u,v,cost_nine]


def rangeGap (k : ℕ) : Set ℝ :=
  {x | ∃ (n : ℕ) (P : CubeFamily (Fin n)), k ≤ #P ∧ Joined P ∧ Reduces P ∧
    ClassAverage.gap P = x}

theorem at_eight (rule : Rule α) (cl : Joined P) (r : Reduces P) (m : 8 ≤ #P) :
    10/3-lg 9/2 ≤ ClassAverage.gap P := by
  have p : (0:ℝ) < #P := by exact_mod_cast (by omega : 0 < #P)
  rw [ClassAverage.gap,le_sub_iff_add_le,le_div_iff₀ p]
  rcases le_or_gt #P 9 with e|e
  · have v := short_cost cl r e
    rcases (show #P=8 ∨ #P=9 by omega) with t|t
    · have u := log_dyadic 3
      norm_num at u
      rw [t] at v ⊢
      push_cast at v ⊢
      linarith only [v,comparison.2,u]
    rw [t] at v ⊢
    push_cast at v ⊢
    linarith only [v]
  linarith only [ten rule cl r e,mul_lt_mul_of_pos_right comparison.2 p]

theorem at_seven (rule : Rule α) (cl : Joined P) (r : Reduces P) (m : 7 ≤ #P) :
    22/7-lg 7/2 ≤ ClassAverage.gap P := by
  rcases m.eq_or_lt with e|e
  · have v := short_cost cl r (by omega)
    rw [ClassAverage.gap,← e,le_sub_iff_add_le,le_div_iff₀ (by norm_num)]
    rw [← e] at v
    push_cast at v ⊢
    linarith only [v]
  exact comparison.1.le.trans (at_eight rule cl r e)

theorem least_seven (rules : ∀ n : ℕ, Rule (Fin n)) :
    IsLeast (rangeGap 7) (22/7-lg 7/2) := by
  obtain ⟨c,_,_,a,_,_,z,_⟩ := examples
  refine ⟨⟨5,seven,by omega,c,downward witness_reduces (by decide +kernel),?_⟩,?_⟩
  · rw [ClassAverage.gap,a,← CountAll.whole_weight,z]
    norm_num
  rintro _ ⟨n,P,m,t,r,rfl⟩
  exact at_seven (rules n) t r m

theorem least_nine (rules : ∀ n : ℕ, Rule (Fin n)) (k : ℕ) (s : 8 ≤ k) (v : k ≤ 9) :
    IsLeast (rangeGap k) (10/3-lg 9/2) := by
  obtain ⟨_,_,c,_,_,a,_,_,z⟩ := examples
  refine ⟨⟨5,nine,by omega,c,witness_reduces,?_⟩,?_⟩
  · rw [ClassAverage.gap,a,← CountAll.whole_weight,z]
    norm_num
  rintro _ ⟨n,P,m,t,r,rfl⟩
  exact at_eight (rules n) t r (by omega)

end Frankl.QuarterMean
