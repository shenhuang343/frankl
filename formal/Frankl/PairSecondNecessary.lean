module

public import Frankl.PairSecondUpper

/-!
# Excluding a fixed column from the lower pair
-/

@[expose] public section
namespace Frankl.PairSecond
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour PairCounting PairAll

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

lemma Parts.selected (t : Parts V E U W) (d : Narrow V E) (j : J ⊆ V)
    (p : charge V J E < 100*lack V E) : J ⊆ U := by
  intro i hi
  by_contra z
  have g : imbalance V E i ≤ bonusSum V J E :=
    single_le_sum (f:=imbalance V E) (fun _ h => positive d.cut.fit d.cut.rises (j h)) hi
  rw [t.support.fixed _ (mem_sdiff.mpr ⟨j hi,z⟩),d.size] at g
  rw [PairCore.charge,d.rim_eq,d.size] at p
  linarith only [p,g]

def Pattern (V : Finset α) (A : CubeFamily α) : Prop :=
  ∃ i ∈ V, ∃ U ⊆ V.erase i, #((V.erase i) \ U) = 4 ∧
    ∃ W ⊆ U, #W = 5 ∧ ∃ J ⊆ U, #J = 2 ∧
      A = gate i (V.erase i) J (upperPart (V.erase i) U W)

theorem needed (m : Model V A) (a : 10 ≤ #V) (b : #V ≤ 15) : Pattern V A := by
  obtain ⟨i,h,J,j,k,E,d,e,g,rfl⟩ := m
  have z := card_erase_add_one h
  have n := narrow_of_cost (by omega) (by omega) j d e g
  obtain ⟨U,W,t⟩ := n.parts
  obtain ⟨u,w⟩ := t.sizes n
  exact ⟨i,h,U,t.support.sub,u,W,t.sub,w,J,t.selected n j g,k,by rw [t.shape n]⟩


end Frankl.PairSecond
