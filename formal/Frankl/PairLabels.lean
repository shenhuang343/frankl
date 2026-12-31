module

public import Frankl.PairMiddle

/-!
# Counting labelled choices without identifying permutations
-/

@[expose] public section
namespace Frankl.PairCounting
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

abbrev Code (α : Type*) := α × Finset α × Finset α

def indexed (V : Finset α) (i : α) : Finset (Code α) :=
  (powersetCard 2 (V.erase i) ×ˢ powersetCard 4 (V.erase i)).image (Prod.mk i)

def codes (V : Finset α) : Finset (Code α) := V.biUnion (indexed V)

lemma indexed_iff (b : α) :
    (i,J,W) ∈ indexed V b ↔ b = i ∧ (J ⊆ V.erase b ∧ #J = 2) ∧ (W ⊆ V.erase b ∧ #W = 4) := by
  simp [indexed,mem_powersetCard]
  exact and_comm

lemma codes_iff :
    (i,J,W) ∈ codes V ↔ i ∈ V ∧ (J ⊆ V.erase i ∧ #J = 2) ∧ (W ⊆ V.erase i ∧ #W = 4) := by
  simp [codes,indexed_iff]

lemma indexed_count (a : i ∈ V) :
    #(indexed V i) = (#V-1).choose 2 * (#V-1).choose 4 := by
  rw [indexed,card_image_of_injective _ (show Function.Injective (Prod.mk i : Finset α × Finset α →
    Code α) from fun x y e => congrArg Prod.snd e),card_product,card_powersetCard,card_powersetCard,
    card_erase_of_mem a]

theorem number (V : Finset α) :
    #(codes V) = #V*((#V-1).choose 2 * (#V-1).choose 4) := by
  have h : (V : Set α).PairwiseDisjoint (indexed V) := by
    intro i _ j _ e
    apply disjoint_left.mpr
    rintro ⟨a,J,W⟩ x y
    exact e ((indexed_iff i |>.mp x).1.trans (indexed_iff j |>.mp y).1.symm)
  rw [codes,card_biUnion h,sum_congr rfl (fun i hi => indexed_count hi),sum_const,smul_eq_mul]


end Frankl.PairCounting
