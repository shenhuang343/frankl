module

public import Frankl.PairOptFinal

/-!
# The remaining violation is concentrated on a face of codimension three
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

noncomputable abbrev hole (U : Finset α) (D : CubeFamily α) := QuarterFC.level U (face₀ U D)
noncomputable abbrev edge (U : Finset α) (D : CubeFamily α) := rim U (face₀ U D)
noncomputable def deficit (V U : Finset α) (f : α → ℝ) := 75 - ∑ i ∈ V \ U, f i

structure Core (V : Finset α) (A : CubeFamily α) (f : α → ℝ) (D : CubeFamily α)
    (U : Finset α) : Prop extends Witness V A f D where
  support : Support V D U

lemma Core.count (c : Core V A f D U) : #(V \ U) = 3 :=
  c.three c.support

lemma Core.bottom (c : Core V A f D U) : Cut U (face₀ U D) :=
  c.support.cut c.cut

lemma Core.hole_size (c : Core V A f D U) :
    hole U D = 1-8*lack V D := by
  have a := c.support.size c.cut
  rw [c.count] at a
  change 1-hole U D = _ at a
  linarith only [a]

lemma Core.initial (c : Core V A f D U) :
    0 ≤ hole U D ∧ hole U D ≤ 3/25 :=
  ⟨(level_between c.bottom.fit).1,by linarith only [c.hole_size,c.mid]⟩

lemma Core.profile (c : Core V A f D U) : Admissible (hole U D) (edge U D) := by
  have p := c.bottom.profile.reflect
  rw [sub_sub_cancel] at p
  exact p

lemma Core.start_cost (c : Core V A f D U) (l : ∀ j ∈ V, L ≤ f j) :
    L*edge U D < deficit V U f*(1-hole U D) := by
  apply lt_of_le_of_lt _ (c.residual c.support)
  exact lower_sum c.bottom fun i hi => l i (c.support.sub hi)

lemma Core.positive_gap (c : Core V A f D U) : 0 < deficit V U f := by
  have l := c.start_cost c.min22
  have t : 0 ≤ edge U D := total_pos c.bottom
  by_contra! h
  linarith only [l,t,mul_nonpos_of_nonpos_of_nonneg h
    (show 0 ≤ 1-hole U D by linarith only [c.initial.2])]

lemma Core.cost (c : Core V A f D U) (l : ∀ j ∈ V, L ≤ f j) :
    L*edge U D < deficit V U f := by
  linarith only [c.start_cost l,mul_nonneg c.positive_gap.le c.initial.1]

lemma Core.v_cap (c : Core V A f D U) (hi : i ∈ V \ U) :
    missed V A i ≤ 31/512+hole U D/4 := by
  linarith only [c.hole_size,c.fixed_omissions c.support hi]

lemma Core.sum_bound (c : Core V A f D U)
    (p : ∀ i ∈ V \ U, 25-f i ≤ x) : deficit V U f ≤ 3*x := by
  have e : ∑ i ∈ V \ U, (25-f i) ≤ ∑ _ ∈ V \ U, x := sum_le_sum p
  rw [sum_sub_distrib,sum_const,sum_const,c.count] at e
  norm_num at e
  unfold deficit
  linarith only [e]


end Frankl.PairThree
