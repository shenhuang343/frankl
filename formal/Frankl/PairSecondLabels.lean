module

public import Frankl.PairSecondCodes

/-!
# Counting labels for all pivots
-/

@[expose] public section
namespace Frankl.PairSecondList
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour PairCounting PairAll PairSecond

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

lemma atPoint_iff {T : TripleSets α} :
    (i,T) ∈ atPoint V j ↔ j = i ∧ T ∈ options (V.erase j) := by
  simp [atPoint]
  exact and_comm

lemma labels_iff (a : 10 ≤ #V) :
    (i,U,W,J) ∈ labels V ↔ i ∈ V ∧ Choice (V.erase i) U W ∧ J ⊆ U ∧ #J = 2 := by
  simp [labels,atPoint_iff]
  intro h
  exact options_iff (by rw [card_erase_of_mem h];omega)

def number (n : ℕ) :=
  n * ((n-1).choose 4 * ((n-5).choose 5 * (n-5).choose 2))

lemma atPoint_size (a : 10 ≤ #V) (h : i ∈ V) :
    #(atPoint V i) = (#V-1).choose 4 * ((#V-5).choose 5 * (#V-5).choose 2) := by
  rw [atPoint,card_image_of_injective _ (show Function.Injective (Prod.mk i :
    TripleSets α → Label α) from fun _ _ e => congrArg Prod.snd e),
    options_size,card_erase_of_mem h,Nat.choose_symm (show 4 ≤ #V-1 by omega),
    show #V-1-4 = #V-5 by omega]

theorem label_count (a : 10 ≤ #V) : #(labels V) = number #V := by
  have e : (V : Set α).PairwiseDisjoint (atPoint V) := by
    intro i _ j _ h
    apply disjoint_left.mpr
    rintro ⟨k,T⟩ g v
    exact h ((atPoint_iff.mp g).1.trans (atPoint_iff.mp v).1.symm)
  rw [labels,card_biUnion e,sum_congr rfl (fun i hi => atPoint_size a hi),sum_const,smul_eq_mul]
  rfl

theorem values : (List.range 6).map (fun k => number (k+10)) =
    [12600,207900,1746360,10090080,45405360,170270100] := by decide +kernel


end Frankl.PairSecondList
