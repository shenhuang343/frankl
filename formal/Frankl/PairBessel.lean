module

public import Frankl.FourthFaces

/-!
# Two upper bounds on the sum of squared imbalances
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}

theorem bessel (V : Finset α) (f : Finset α → ℝ) :
    linear f V ≤ scatter f V ∧ 2*linear f V ≤ oddPart f V := by
  induction V using Finset.induction_on generalizing f with
  | empty => simp [oddPart,opposing,squares,scatter,linear,DenseFC.mass,sq]
  | @insert i V o ih =>
    obtain ⟨a,b⟩ := ih (plusPart f i)
    obtain ⟨c,d⟩ := odd_range V (diffPart f i)
    rw [scatter] at d
    rw [linear_split f o,scatter_split f o,odd_split f o]
    constructor <;> linarith only [a,b,c,d]

theorem indicator (p : P ⊆ V.powerset) :
    linear (flag P) V ≤ (2^#V-(#P:ℝ))*#P ∧
    2*linear (flag P) V ≤ (2:ℝ)^#V*#P := by
  obtain ⟨a,b⟩ := bessel V (flag P)
  obtain ⟨m,n⟩ := moments p
  rw [scatter,m,n] at a
  rw [oddPart,n] at b
  have r : 0 ≤ opposing (flag P) (flag P) V := by
    have t (X) : 0 ≤ flag P X := by unfold flag; split <;> norm_num
    exact sum_nonneg fun X _ => mul_nonneg (t X) (t _)
  constructor
  · linarith only [a]
  linarith only [b,mul_nonneg (show (0:ℝ) ≤ 2^#V by positivity) r]

lemma diff_linear (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (c : A ⊆ B)
    (s : Rising V A) (t : Rising V B) :
    linear (flag (B \ A)) V = ∑ j ∈ V, (mark j B - mark j A)^2 := by
  have w (X) : flag (B \ A) X = flag B X - flag A X := by
    by_cases x : X ∈ A
    · simp [flag,x,c x]
    simp [flag,x]
  refine sum_congr rfl fun j hj => congrArg (· ^ 2) ?_
  rw [← (edge_moments a s hj).1,← (edge_moments b t hj).1,
    DenseFC.mass,DenseFC.mass,DenseFC.mass,← sum_sub_distrib]
  exact sum_congr rfl fun X _ => by simp only [diffPart,w];ring

lemma identity (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (c : A ⊆ B)
    (s : Rising V A) (t : Rising V B) :
    second (insert i V) (stack i A B) + linear (flag (B \ A)) V =
      ((#B:ℝ)-#A)^2 + 2*(second V A + second V B) := by
  rw [diff_linear a b c s t,second,second,second,sum_insert o,
    mark_stack o a b,add_assoc,← sum_add_distrib,← sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun j hj => by rw [other_mark o a b j hj];ring

end Frankl.PairFC
