module

public import Frankl.PairOptTwo

/-!
# The lower interval requires three fixed coordinates
-/

@[expose] public section
namespace Frankl.PairOpt
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

lemma Witness.cap22 (w : Witness V A f D) : Capped V A (201/1000) :=
  w.capped (by linarith only [w.mid])

lemma Witness.min22 (w : Witness V A f D) : ∀ i ∈ V, 22 ≤ f i :=
  w.weights.floor w.cap22 floor22

lemma Witness.fixed122 (w : Witness V A f D) (p : Support V D U) :
    ∀ i ∈ V \ U, 122/5 ≤ f i := by
  intro i hi
  exact w.weights.fixed_low w.min22 (mem_sdiff.mp hi).1
    (by linarith only [w.fixed_omissions p hi,w.mid])

lemma Witness.low_zero (w : Witness V A f D) (p : Support V D U)
    (e : #(V \ U) = 0) (h : lack V D ≤ 7/50) : False := by
  have g := w.smaller p e floor22 line22 (by norm_num) w.cap22 (by norm_num)
    (w.fixed122 p) (by push_cast; linarith only [h])
  have b := w.rest_bound p e w.min22 steep22
  norm_num at g b
  exact no_zero w.mid.le h g b

lemma Witness.low_one (w : Witness V A f D) (p : Support V D U)
    (e : #(V \ U) = 1) (h : lack V D ≤ 7/50) : False := by
  have g := w.smaller p e floor22 line22 (by norm_num) w.cap22 (by norm_num)
    (w.fixed122 p) (by push_cast; linarith only [h])
  have b := w.rest_bound p e w.min22 steep22
  norm_num at g b
  refine no_one w.mid.le h ?_ b
  norm_num
  exact g

lemma Witness.low_pair (w : Witness V A f D) (p : Support V D U)
    (e : #(V \ U) = 2) (h : lack V D ≤ 7/50) : False := by
  rcases le_total (13/100) (lack V D) with l|l
  · exact w.low_two p e l h
  have g := w.smaller p e floor22 line22 (by norm_num) w.cap22 (by norm_num)
    (w.fixed122 p) (by push_cast; linarith only [l])
  have b := w.rest_bound p e w.min22 steep22
  norm_num at g b
  refine no_two w.mid.le l ?_ b
  norm_num
  exact g

theorem Witness.lower (w : Witness V A f D) (p : Support V D U)
    (h : lack V D ≤ 7/50) : #(V \ U) = 3 := by
  have g := w.few p
  rcases (show #(V \ U) = 0 ∨ #(V \ U) = 1 ∨ #(V \ U) = 2 ∨ #(V \ U) = 3
      by omega) with e|e|e|e
  · exact (w.low_zero p e h).elim
  · exact (w.low_one p e h).elim
  · exact (w.low_pair p e h).elim
  exact e


end Frankl.PairOpt
