module

public import Frankl.InsideSharp

/-!
# A six-row limit on mean bounds from the internal condition
-/

@[expose] public section
namespace Frankl.FullRows
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def six : CubeFamily (Fin 5) :=
  {∅,{0,2,3},{1,2,3},{0,1,2,3},{0,1,4},{0,1,2,3,4}}

lemma six_closed : Joined six := by
  unfold LocalWeights.Joined
  decide +kernel

lemma six_pass : Reduces six := by
  let A : CubeFamily (Fin 5) := {∅}
  let V : Finset (Fin 5) := {2,3}
  let B : CubeFamily (Fin 5) := {{2,3}}
  let C : CubeFamily (Fin 5) := {{2,3},{1,2,3}}
  let D : CubeFamily (Fin 5) := {{0,1},{0,1,2,3}}
  have a : Reduces A := by
    rw [usable]
    intro S s
    obtain ⟨i,t⟩ := s
    exact ⟨i,t,no_support (V:=∅) (by simp) (by simp [A]) S⟩
  have b : Reduces (stack 1 A B) := adjoin (V:=V)
    (by dsimp +zetaDelta only; decide +kernel) (by dsimp +zetaDelta only; decide +kernel) (by dsimp +zetaDelta only; decide +kernel) a (by dsimp +zetaDelta only; decide +kernel)
  have c : Reduces (stack 0 (stack 1 A B) C) := adjoin (V:=insert 1 V)
    (by dsimp +zetaDelta only; decide +kernel) (by dsimp +zetaDelta only; decide +kernel) (by dsimp +zetaDelta only; decide +kernel) b (by dsimp +zetaDelta only; decide +kernel)
  have d : Reduces (stack 4 (stack 0 (stack 1 A B) C) D) := adjoin (V:=insert 0 (insert 1 V))
    (by dsimp +zetaDelta only; decide +kernel) (by dsimp +zetaDelta only; decide +kernel) (by dsimp +zetaDelta only; decide +kernel) c (by dsimp +zetaDelta only; decide +kernel)
  rwa [show stack 4 (stack 0 (stack 1 A B) C) D = six by dsimp +zetaDelta only; decide +kernel] at d

theorem six_weight :
    #six = 6 ∧ (∑ X ∈ six, #X) = 18 ∧ ∃ i, #six ≤ 2*#(six.filter (i ∈ ·)) := by
  decide +kernel

theorem six_gap : gap six = 3-lg 6/2 := by
  obtain ⟨t,w,_⟩ := six_weight
  rw [ClassAverage.gap,t,AverageGap.mass,← Nat.cast_sum,w]
  norm_num

end Frankl.FullRows
