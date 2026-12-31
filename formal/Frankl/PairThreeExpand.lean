module

public import Frankl.PairThreeSlices

/-!
# Decomposing a weighted inequality over all fixed patterns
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

noncomputable def net (V : Finset α) (D : CubeFamily α) (f : α → ℝ) (z : ℝ) :=
  z*lack V D-cash V D f

lemma net_split (o : i ∉ V) (d : Cut (insert i V) D) (f : α → ℝ) (z : ℝ) :
    2*net (insert i V) D f z = net V (face₀ V D) f (z-f i)+
      net V (face₁ i V D) f (z+f i) := by
  have a := split_lack o d.low.fit d.high.fit
  have b := split_cash o d.low.fit d.high.fit f
  rw [← EdgeStability.split o d.fit] at a b
  unfold net
  linarith only [b,congrArg (z*·) a]

theorem net_all (a : Disjoint S U) (d : Cut (S ∪ U) D) (f : α → ℝ) (z : ℝ) :
    2^#S*net (S ∪ U) D f z =
      ∑ X ∈ S.powerset, net U (part U X D) f (z-(∑ j ∈ S, f j)+2*(∑ j ∈ X, f j)) := by
  induction S using Finset.induction_on generalizing D z with
  | empty =>
    rw [empty_union] at d
    simp [part_none d.fit]
  | @insert i S o ih =>
    obtain ⟨g,b⟩ := disjoint_insert_left.mp a
    have k : i ∉ S ∪ U := fun h => (mem_union.mp h).elim o g
    rw [insert_union] at d
    rw [insert_union,card_insert_of_notMem o,pow_succ,mul_assoc,net_split k d,
      mul_add,ih b d.low,ih b d.high,sum_powerset_insert o,← sum_add_distrib,
      ← sum_add_distrib,sum_insert o]
    refine sum_congr rfl fun X hx => ?_
    have c := mem_powerset.mp hx
    have l : i ∉ X := fun h => o (c h)
    rw [part_low c,part_high c,sum_insert l]
    congr 2 <;> ring

lemma net_total (a : Disjoint S U) (v : S ∪ U = V) (d : Cut V D)
    (f : α → ℝ) (z : ℝ) :
    2^#S*net V D f z =
      ∑ X ∈ S.powerset, net U (part U X D) f (z-(∑ j ∈ S, f j)+2*(∑ j ∈ X, f j)) := by
  subst V
  exact net_all a d f z


end Frankl.PairThree
