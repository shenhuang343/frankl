module

public import Frankl.PairReflection

/-!
# A second use of reflection after splitting in one direction
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma stack_rim (o : i ∉ V) (a : Cut V A) (b : Cut V B) :
    rim (insert i V) (stack i A B) =
      QuarterFC.direction (insert i V) (stack i A B) i + (rim V B+rim V A)/2 := by
  unfold rim QuarterFC.direction
  rw [stack_total o a.fit b.fit,card_insert_of_notMem o,pow_succ]
  ring

lemma stack_square (o : i ∉ V) (a : Cut V A) (b : Cut V B) :
    (QuarterFC.direction (insert i V) (stack i A B) i)^2 + square V A/4 ≤
      square (insert i V) (stack i A B) := by
  have e := stack_second o a.fit b.fit a.rises b.rises
  have l : 0 ≤ second V B := sum_nonneg fun _ _ => sq_nonneg _
  unfold square QuarterFC.direction
  rw [card_insert_of_notMem o,pow_succ (2:ℝ) #V]
  have t : square V A / 4 = second V A / ((2:ℝ)^#V*2)^2 := by
    unfold square
    ring
  unfold square at t
  rw [div_pow,t,← add_div,div_le_div_iff_of_pos_right (by positivity)]
  linarith only [e,l]

structure Division (u s T d r y : ℝ) : Prop where
  upper : Admissible (u-d) r
  lower : Admissible (u+d) y
  positive : 0 ≤ y
  bound : d ≤ u
  size : s = d+(r+y)/2
  squares : d^2+moment (u+d) y/4 ≤ T

lemma divide (d : Cut V D) (hi : i ∈ V) :
    ∃ r y, Division (1-QuarterFC.level V D) (rim V D) (square V D)
      (QuarterFC.direction V D i) r y := by
  have o := notMem_erase i V
  have g : Cut (insert i (V.erase i)) D := by rwa [insert_erase hi]
  have a := g.low
  have b := g.high
  have l := stack_rim o a b
  have h := stack_square o a b
  rw [← EdgeStability.split o g.fit,insert_erase hi] at l h
  have p := a.profile
  have q := b.profile
  have e := moment_bound a
  obtain ⟨z,t⟩ := own_level d.fit hi
  rw [z,sub_sub_eq_add_sub] at p e
  rw [t,← sub_sub] at q
  refine ⟨_,_,q,?_,total_pos a,space_max d i hi,l,?_⟩
  · convert p using 1
    ring
  rw [show 1-QuarterFC.level V D+QuarterFC.direction V D i =
    1+QuarterFC.direction V D i-QuarterFC.level V D by ring]
  linarith only [e,h]

end Frankl.PairClosure
