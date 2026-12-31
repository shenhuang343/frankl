module

public import Frankl.PairOptTopArc

/-!
# Every minimal principal violation requires three fixed directions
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

lemma boost_direction (d : Cut V D) (l : ∀ j ∈ V, 47/2 ≤ f j)
    (hi : i ∈ V) (h : 497/20 ≤ f i) :
    47/2*rim V D+27/20*imbalance V D i ≤ cash V D f := by
  have b : ∑ j ∈ V, (if j = i then 27/20*imbalance V D i else 0) =
      27/20*imbalance V D i := by simp [hi]
  rw [← entries,mul_sum,← b,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  change _ ≤ imbalance V D j * f j
  have p : 0 ≤ imbalance V D j := positive d.fit d.rises hj
  change 47/2*imbalance V D j + _ ≤ _
  split
  next a =>
    subst j
    linarith only [mul_le_mul_of_nonneg_left h p]
  next => linarith only [mul_le_mul_of_nonneg_left (l j hj) p]

theorem Witness.high_pair (w : Witness V A f D) (p : Support V D U)
    (e : #(V \ U) = 2) (h : 39/256 ≤ lack V D) : False := by
  have a := p.size w.cut
  rw [e] at a
  have l : 39/64 ≤ lack U (face₀ U D) := by linarith only [a,h]
  have u : lack U (face₀ U D) ≤ 159/256 := by linarith only [a,w.upper]
  have z := w.two_fixed p e (by linarith only [h])
  have d := p.cut w.cut
  have m (i) (hi : i ∈ U) := w.min47 h i (p.sub hi)
  have s : rim U (face₀ U D) ≤ 661/1000 := by linarith only [z,lower_sum d m,u]
  obtain ⟨i,v⟩ := dominant d (by linarith only [l]) (by linarith only [u])
  have b := two_heavy l u (total_pos d) s (moment_upper d v.bound)
  obtain ⟨r,y,r₀,y₀,_,t,_⟩ := v.divide d
  have x := two_strong l u s b r₀ y₀ t
  have k := p.direction w.cut v.mem
  rw [e] at k
  have g := w.weights.special (w.min47 h) (p.sub v.mem)
    (by linarith only [h,w.le_cap (p.sub v.mem),k,x])
  linarith only [u,z,x,last_arc d.profile l u,boost_direction d m v.mem g]

theorem Witness.three (w : Witness V A f D) (p : Support V D U) : #(V \ U) = 3 := by
  rcases w.either with l|h
  · exact w.lower p l
  have g := w.few p
  rcases (show #(V \ U) = 0 ∨ #(V \ U) = 1 ∨ #(V \ U) = 2 ∨ #(V \ U) = 3
      by omega) with e|e|e|e
  · exact (w.high_zero p e h).elim
  · exact (w.high_one p e h).elim
  · exact (w.high_pair p e h).elim
  exact e


end Frankl.PairOpt
