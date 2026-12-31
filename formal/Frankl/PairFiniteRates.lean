module

public import Frankl.PairFiniteVolume

/-!
# Three bounds for the weights and for the minimum size of a nonempty upper omission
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

lemma Case.min23 (w : Case V A f D U) (z : 73/512 ≤ lack V D) :
    ∀ i ∈ V, 23 ≤ f i :=
  w.weights.floor (w.capped (by linarith only [z])) floor23

lemma Case.min47 (w : Case V A f D U) (z : 78/512 ≤ lack V D) :
    ∀ i ∈ V, 47/2 ≤ f i :=
  w.weights.floor (w.capped (by linarith only [z])) floor47

lemma Case.fixed_rates (w : Case V A f D U) (x : lack V D*512 = k)
    (hi : i ∈ V \ U) :
    (fixedRate k:ℝ)/10 ≤ f i := by
  rw [fixedRate]
  split
  · have e := w.weights.fixed_low w.min22 (mem_sdiff.mp hi).1 (by linarith only [w.lower,w.fixed hi])
    norm_num
    linarith only [e]
  next g =>
    have z : (73:ℝ) ≤ k := by exact_mod_cast (show 73 ≤ k by omega)
    rw [w.weights.ceiling (mem_sdiff.mp hi).1 w.min22 steep22
      (by linarith only [x,z,w.fixed hi])]
    norm_num

lemma Case.rates (w : Case V A f D U) (x : lack V D*512 = k) (hi : i ∈ V) :
    (PairEnumeration.rate k:ℝ)/10 ≤ f i := by
  rw [PairEnumeration.rate]
  split
  · norm_num
    exact w.min22 i hi
  next b =>
    split
    · have z : (73:ℝ) ≤ k := by exact_mod_cast (show 73 ≤ k by omega)
      norm_num
      exact w.min23 (by linarith only [x,z]) i hi
    next h =>
      have z : (78:ℝ) ≤ k := by exact_mod_cast (show 78 ≤ k by omega)
      norm_num
      exact w.min47 (by linarith only [x,z]) i hi

lemma Case.missing_upper (w : Case V A f D U) (x : lack V D*512 = k) (hi : i ∈ U) :
    (sideSize k:ℝ) - 1 < (lack V D - imbalance V D i)*256 := by
  have p := w.support.sub hi
  have t := w.support.active i hi
  rw [sideSize]
  split
  · norm_num
    linarith only [w.separated w.min22 steep22 p t]
  next b =>
    split
    · have z : (73:ℝ) ≤ k := by exact_mod_cast (show 73 ≤ k by omega)
      norm_num
      linarith only [w.separated (w.min23 (by linarith only [x,z])) steep23 p t]
    next h =>
      have z : (78:ℝ) ≤ k := by exact_mod_cast (show 78 ≤ k by omega)
      norm_num
      linarith only [w.separated (w.min47 (by linarith only [x,z])) steep47 p t]


end Frankl.PairFinite
