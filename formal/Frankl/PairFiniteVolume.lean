module

public import Frankl.PairFiniteStart

/-!
# The scaled size of a minimal violation is between 58 and 80
-/

@[expose] public section
namespace Frankl.PairFinite
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

lemma arc_57 (l : 1/12 ≤ u) (h : u ≤ 57/512) :
    75*u ≤ (25-18*(5/16-u))*(u+1/4)+18*moment u (u+1/4) := by
  unfold moment
  linarith only [l,h,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]

theorem Case.lower (w : Case V A f D U) : 57/512 < lack V D := by
  have x := w.capped (b:=23/100) (by linarith only [w.low])
  have l (i) (hi : i ∈ V) :
      (25-18*(5/16-lack V D))+18*imbalance V D i ≤ f i := by
    linarith only [w.cap hi,w.weights.line (w.weights.floor x floor20) line20 (by norm_num) x i hi]
  have g := Deficit.of_cut w.cut (by linarith only [w.big,w.cost]) (by norm_num) l w.fails
  by_contra! h
  have a := g.below (by norm_num) (by linarith only [w.low]) (arc_57 w.low.le h)
  exact a.not_ge (extra_quarter w.cut.profile w.low.le (by linarith only [h]))

lemma Case.count (w : Case V A f D U) :
    ∃ k : ℕ, 58 ≤ k ∧ k ≤ 80 ∧ lack V D * 512 = k := by
  obtain ⟨k,_,a,_⟩ := cut_scaled w.cut w.small
  norm_num at a
  have p : 57 < (k:ℝ) := by linarith only [w.lower,a]
  have b : (k:ℝ) ≤ 80 := by linarith only [w.big,a]
  exact ⟨k,by exact_mod_cast p,by exact_mod_cast b,a⟩

lemma Case.min22 (w : Case V A f D U) : ∀ i ∈ V, 22 ≤ f i := by
  obtain ⟨k,l,_,a⟩ := w.count
  have b : (58:ℝ) ≤ k := by exact_mod_cast l
  exact w.weights.floor (w.capped (by linarith only [b,a])) floor22

lemma Case.fixed (w : Case V A f D U) (hi : i ∈ V \ U) :
    missed V A i ≤ 5/16-2*lack V D := by
  linarith only [w.cap (mem_sdiff.mp hi).1,w.support.fixed i hi]


end Frankl.PairFinite
