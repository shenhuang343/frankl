module

public import Frankl.IndicatorEnergy

/-!
# An additional lower bound from a Boolean derivative
-/

@[expose] public section
namespace Frankl.SharpFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma deficit (o : i ∉ V) (f : Finset α → ℝ) :
    4*scatter f (insert i V) +
      (strain (diffPart f i) V - 2*scatter (diffPart f i) V) ≤
    strain f (insert i V) + 2*linear f (insert i V) := by
  rw [scatter_split _ o,strain_split _ o,linear_split _ o]
  have a := (two_levels V (plusPart f i)).2
  unfold scatter at a ⊢
  linarith only [a]

theorem derivative_bound (o : i ∉ V) (p : P ⊆ (insert i V).powerset)
    (r : Rising (insert i V) P) :
    4*((2:ℝ)^#(insert i V)-#P)*#P +
      (2^#V * edgeSum V (diffPart (flag P) i) - 2*(2^#V*mark i P - (mark i P)^2)) ≤
    2^#(insert i V)*total (insert i V) P + 2*second (insert i V) P := by
  have g := deficit o (flag P)
  obtain ⟨m,v⟩ := moments p
  obtain ⟨d,t⟩ := edge_moments p r (mem_insert_self i V)
  rw [diff_mass _ o] at d
  rw [diff_squares _ o] at t
  rw [scatter,m,v,scatter,d,t,strain,strain,linear,
    sum_congr rfl (fun j hj => (edge_moments p r hj).2),
    sum_congr rfl (fun j hj => congrArg (· ^ 2) (edge_moments p r hj).1)] at g
  rw [FinerFC.total,second,edgeSum]
  linarith only [g]

def Bonus (h s t d : ℝ) : Prop :=
  ∃ y, Admissible (2*d) y ∧ 4*h*(1-h) + y/4 - d + 2*d^2 ≤ s+2*t

lemma normalize {N M e n s t d : ℝ} (m : 0 < M) (z : N = 2*M)
    (b : Admissible (d/M) (e/M))
    (r : 4*(N-n)*n + (M*e - 2*(M*d-d^2)) ≤ N*s + 2*t) :
    Bonus ((N-n)/N) (s/N) (t/N^2) (d/N) := by
  subst N
  refine ⟨e/M,?_,?_⟩
  · rwa [show 2*(d/(2*M)) = d/M by field_simp]
  field_simp
  linarith only [r]

theorem bonus (p : P ⊆ V.powerset) (r : Rising V P) (hi : i ∈ V) :
    Bonus (((2:ℝ)^#V - #P) / 2^#V) (total V P / 2^#V)
      (second V P / (2^#V)^2) (mark i P / 2^#V) := by
  have o := notMem_erase i V
  have q : P ⊆ (insert i (V.erase i)).powerset := by rwa [insert_erase hi]
  have t : Rising (insert i (V.erase i)) P := by rwa [insert_erase hi]
  have x := derivative_bound o q t
  rw [insert_erase hi] at x
  exact normalize (by positivity) (by rw [mul_comm,← pow_succ,card_erase_add_one hi])
    (side_profile o q t) x

end Frankl.SharpFC
