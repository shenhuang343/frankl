module

public import Frankl.PairNecessary

/-!
# Upper bounds for imbalances in every remaining coordinate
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

theorem Witness.smaller (w : Witness V A f D) (p : Support V D U) (e : #(V \ U) = n)
    (bound : FloorBound b L) (price : LineBound b L a)
    (l : 0 ≤ a) (k : Capped V A b) (r : 0 < L)
    (h : ∀ i ∈ V \ U, t ≤ f i)
    (y : (75-(n:ℝ)*t)*(2^n*lack V D) ≤ L) :
    Deficit (2^n*lack V D) (rim U (face₀ U D)) (intercept a (lack V D))
      (a/2^n) ((75-(n:ℝ)*t)*(2^n*lack V D)) := by
  have g := p.cut w.cut
  have u := w.residual_bound p h
  have x := w.residual_line p bound price l k
  rw [p.size w.cut,e] at u
  rw [e] at x
  have o : rim U (face₀ U D) ≤ 1 := by
    apply le_of_mul_le_mul_left _ r
    rw [mul_one]
    exact (lower_sum g (fun i hi => w.weights.floor k bound i (p.sub hi))).trans (u.le.trans y)
  rw [← e,← p.size w.cut] at u ⊢
  rw [← e] at x
  exact Deficit.of_cut g o (by positivity) x u

lemma Witness.max_rest (w : Witness V A f D) (p : Support V D U)
    (l : ∀ j ∈ V, L ≤ f j) (a : Steep b L) (i) (hi : i ∈ U) :
    imbalance U (face₀ U D) i ≤ (2:ℝ)^#(V \ U)*(lack V D-b) := by
  rw [p.direction w.cut hi]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [w.separated l a (p.sub hi) (p.active i hi)]) (by positivity)

lemma moment_upper (d : Cut V D) (u : ∀ i ∈ V, imbalance V D i ≤ x) :
    moment (lack V D) (rim V D) ≤ x*rim V D := by
  apply (moment_bound d).trans
  rw [← entries,← entries_sq,mul_sum]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (u i hi) (positive d.fit d.rises hi)

theorem Witness.rest_bound (w : Witness V A f D) (p : Support V D U) (e : #(V \ U) = n)
    (l : ∀ j ∈ V, L ≤ f j) (a : Steep b L) :
    let s := rim U (face₀ U D)
    moment (2^n*lack V D) s ≤ 2^n*(lack V D-b)*s := by
  have k := moment_upper (p.cut w.cut) (w.max_rest p l a)
  rwa [p.size w.cut,e] at k

lemma Witness.fixed_omissions (w : Witness V A f D) (p : Support V D U) (hi : i ∈ V \ U) :
    missed V A i ≤ 159/512-2*lack V D := by
  have e := w.le_cap (mem_sdiff.mp hi).1
  rw [p.fixed i hi] at e
  linarith only [e]


end Frankl.PairOpt
