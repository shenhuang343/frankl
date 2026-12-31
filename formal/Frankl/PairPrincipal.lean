module

public import Frankl.PairProfileTarget

/-!
# Principal feasibility of the greatest auxiliary vector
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

theorem no_witness (e : Reached V A) (w : Witness V A f D) : False := by
  obtain ⟨U,u⟩ := support_exists w.cut
  obtain ⟨i,E,c⟩ := Core.choose (show Core V A f D U from ⟨w,u⟩)
  exact c.impossible e

theorem principal (e : Reached V A) (w : Greatest V A f)
    (a : A ⊆ D) (d : Cut V D) :
    75*lack V D ≤ cash V D f := by
  by_contra! b
  obtain ⟨_,r⟩ := witness_exists e.enough w a d b
  exact no_witness e r

theorem greatest_dual (e : Reached V A) (w : Greatest V A f) :
    Dual V A f 75 := by
  refine ⟨e.fit,by norm_num,fun i hi => le_trans (by norm_num) (w.start e.enough i hi),
    fun a d => principal e w a d,?_⟩
  intro i hi D a d
  have h := w.good i hi D ⟨a,d⟩
  unfold lack at h
  linarith only [h]

theorem dual_exists (e : Reached V A) : ∃ f, Dual V A f 75 := by
  obtain ⟨f,w⟩ := greatest_exists e.enough
  exact ⟨f,greatest_dual e w⟩


end Frankl.PairThree
