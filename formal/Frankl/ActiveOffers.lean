module

public import Frankl.NormalizingRows

/-!
# Controlling every remaining dependency by its point weight
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {y : α → ℝ} {r : ℕ} {q : ℝ}

noncomputable def bestAt (y : α → ℝ) (X : Finset α) (i : α) :=
  petal y (X.erase i)

noncomputable def desired (y : α → ℝ) (X : Finset α) := X.biUnion (bestAt y X)

lemma bestAt_inside (x : 2 ≤ #X) (t : i ∈ X) (y : α → ℝ) :
    bestAt y X i ⊆ (desired y X).erase i ∧ (bestAt y X i).Nonempty := by
  have a := optimal y (skip_one x t)
  exact ⟨subset_erase.mpr ⟨subset_biUnion_of_mem _ t,(subset_erase.mp a.1).2⟩,a.2.1⟩

lemma active_valid (u : Uniform P r) (h : 2 ≤ r) (y : α → ℝ) :
    ValidSets P (desired y) (bestAt y) := by
  intro X x
  have m := u X x
  have n : 2 ≤ #X := by omega
  have v : desired y X ⊆ X := by
    intro j a
    obtain ⟨i,e,b⟩ := mem_biUnion.mp a
    exact mem_of_mem_erase ((optimal y (skip_one n e)).1 b)
  refine ⟨v,?_,fun _ t => bestAt_inside n (v t) y⟩
  obtain ⟨i,b⟩ := card_pos.mp (show 0 < #X by omega)
  obtain ⟨j,g⟩ := (bestAt_inside n b y).2
  have l := mem_of_mem_erase ((bestAt_inside n b y).1 g)
  have w := bestAt_inside n (v l) y
  obtain ⟨k,e⟩ := w.2
  have t := mem_erase.mp (w.1 e)
  exact one_lt_card.mpr ⟨k,t.2,j,l,t.1⟩

lemma best_ge (x : 2 ≤ #X) (t : i ∈ X) (f : j ∈ bestAt y X i) :
    rate y (X.erase i) ≤ y j := by
  have a := optimal y (skip_one x t)
  have b := a.2.2 {j} (singleton_subset_iff.mpr (a.1 f)) (singleton_nonempty _)
  norm_num [FactorCosts.price] at b
  exact b

lemma controlled_best
    (u : Uniform P r) (h : 2 ≤ r)
    (a : ∀ X ∈ P, ∀ i ∈ X, 0 < y i)
    (z : ∀ X ∈ P, ∀ i ∈ X, rate y (X.erase i) < y i) :
    Controlled V (aggregate P (contribution (desired y) (bestAt y))) y (den r) := by
  intro i _ j _ t
  have m : ∃ X ∈ P, 0 < contribution (desired y) (bestAt y) X i j := by
    by_contra! b
    exact t.not_ge (sum_nonpos b)
  obtain ⟨X,x,b⟩ := m
  rw [contribution] at b
  split at b
  next d =>
    have ix := (active_valid u h y X x).1 d
    rw [FactorCosts.toll] at b
    split at b
    next f =>
      obtain ⟨w,p,g⟩ := mem_biUnion.mp d
      exact (chosen_share (u X x) h (a X x) (z X x) p g).le.trans
        (mul_le_mul_of_nonneg_left
          (best_ge (by have r' := u X x;omega) ix f) (zero_le_one.trans (den_gt h).le))
    exact (lt_irrefl _ b).elim
  exact (lt_irrefl _ b).elim

end Frankl.FiniteThreshold
