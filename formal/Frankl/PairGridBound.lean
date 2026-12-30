module

public import Frankl.PairGridEnergy

/-!
# The energy estimate on arbitrary increasing sections
-/

@[expose] public section
namespace Frankl.PairGrid
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}

lemma balance_step {M x y u v a b g k : ℝ} (m : 0 < M)
    (l : k ≤ (M-(y-x))*(y-x)) (h : 2*k ≤ M*(y-x))
    (e : g+k=(y-x)^2+2*(a+b)) :
    cost ((y/M-x/M)/2) +
      (((u/M)+a/M^2)+((v/M)+b/M^2))/2 ≤
        ((y-x+u+v)/(M*2))+g/(M*2)^2 := by
  rw [cost,← max_add_add_right,max_le_iff]
  constructor
  · field_simp
    linarith only [e,h]
  field_simp
  linarith only [e,l]

lemma grid_step (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (c : A ⊆ B)
    (s : Rising V A) (t : Rising V B) :
    cost ((QuarterFC.level V B-QuarterFC.level V A)/2) +
      ((rim V A+square V A)+(rim V B+square V B))/2 ≤
        rim (insert i V) (stack i A B) + square (insert i V) (stack i A B) := by
  obtain ⟨l,h⟩ := indicator (sdiff_subset.trans b : B \ A ⊆ V.powerset)
  rw [card_sdiff_of_subset c,Nat.cast_sub (card_le_card c)] at l h
  unfold rim square QuarterFC.level
  rw [stack_total o a b,mark_stack o a b,card_insert_of_notMem o,pow_succ]
  exact balance_step (by positivity) l h (identity o a b c s t)

lemma mean_bound (a : 0 ≤ x) (b : y ≤ 1) (c : x ≤ y)
    (l : energy x ≤ u) (r : energy y ≤ v)
    (z : cost ((y-x)/2) + (u+v)/2 ≤ t) :
    energy ((x+y)/2) ≤ t := by
  linarith only [energy_step a b c,l,r,z]

theorem grid_estimate (p : P ⊆ V.powerset) (r : Rising V P) :
    energy (QuarterFC.level V P) ≤ rim V P + square V P := by
  induction V using Finset.induction_on generalizing P with
  | empty =>
    rcases EdgeStability.tiny p with rfl|rfl <;>
      norm_num [QuarterFC.level,rim,square,FinerFC.total,second,zero,one]
  | @insert i V o ih =>
    have a : face₀ V P ⊆ V.powerset := filter_subset ..
    have b : face₁ i V P ⊆ V.powerset := filter_subset ..
    have c := nested r
    have s := low_rises i r
    have t := high_rises r
    rw [EdgeStability.split o p,size_split o a b]
    exact mean_bound (level_between a).1 (level_between b).2 (level_mono V c)
      (ih a s) (ih b t) (grid_step o a b c s t)

end Frankl.PairGrid
