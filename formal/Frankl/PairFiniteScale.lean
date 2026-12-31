module

public import Frankl.PairFiniteRates

/-!
# The size and upper-section tests on the residual cube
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

lemma Case.few_fixed (w : Case V A f D U) : #(V \ U) ≤ 3 :=
  w.few w.support

lemma Case.units (w : Case V A f D U) :
    #U ≤ 9-#(V \ U) ∧ (2:ℝ)^#(V \ U)*2^(9-#(V \ U)) = 512 ∧
    (2:ℝ)^#(V \ U)*2^(8-#(V \ U)) = 256 := by
  have f := w.few_fixed
  have h := card_sdiff_add_card_eq_card w.support.sub
  rw [← pow_add,← pow_add,show #(V \ U)+(9-#(V \ U)) = 9 by omega,
    show #(V \ U)+(8-#(V \ U)) = 8 by omega]
  exact ⟨by have := w.small;omega,by norm_num,by norm_num⟩

lemma Case.scaled (w : Case V A f D U) (x : lack V D*512 = k) :
    lack U (face₀ U D)*2^(9-#(V \ U)) = k := by
  rw [w.support.size w.cut,mul_comm _ (lack V D),mul_assoc,w.units.2.1,x]

lemma Case.scaled_up (w : Case V A f D U) (hi : i ∈ U) :
    lack (U.erase i) (face₁ i (U.erase i) (face₀ U D))*2^(8-#(V \ U)) =
    (lack V D-imbalance V D i)*256 := by
  rw [(sections (w.support.cut w.cut).fit hi).2,w.support.size w.cut,
    w.support.direction w.cut hi,← mul_sub,mul_comm _ (lack V D - imbalance V D i),
    mul_assoc,w.units.2.2]

lemma Case.side (w : Case V A f D U) (x : lack V D*512 = k) (i) (hi : i ∈ U) :
    (sideSize k:ℝ) ≤ lack (U.erase i) (face₁ i (U.erase i) (face₀ U D))*2^(8-#(V \ U)) := by
  have b : #(U.erase i) ≤ 8-#(V \ U) := by
    rw [card_erase_of_mem hi]
    have := w.units.1
    omega
  obtain ⟨j,_,a,_⟩ := cut_scaled (split_high (w.support.cut w.cut) hi) b
  have c := w.missing_upper x hi
  rw [← w.scaled_up hi,a] at c
  have z : sideSize k < j+1 := by exact_mod_cast (sub_lt_iff_lt_add.mp c)
  rw [a]
  exact_mod_cast (show sideSize k ≤ j by omega)


end Frankl.PairFinite
