module

public import Frankl.PairSecondUnique

/-!
# Counting the choices once the pivot is fixed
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

abbrev TripleSets (α : Type*) := Finset α × Finset α × Finset α
abbrev Label (α : Type*) := α × TripleSets α

def atSet (U : Finset α) : Finset (TripleSets α) :=
  (powersetCard 5 U ×ˢ powersetCard 2 U).image (Prod.mk U)

def options (V : Finset α) : Finset (TripleSets α) :=
  (powersetCard (#V-4) V).biUnion atSet

def atPoint (V : Finset α) (i : α) : Finset (Label α) :=
  (options (V.erase i)).image (Prod.mk i)

def labels (V : Finset α) := V.biUnion (atPoint V)

lemma atSet_iff :
    (U,W,J) ∈ atSet X ↔ X = U ∧ (W ⊆ X ∧ #W = 5) ∧ (J ⊆ X ∧ #J = 2) := by
  simp [atSet,mem_powersetCard]
  exact and_comm

lemma options_iff (a : 4 ≤ #V) :
    (U,W,J) ∈ options V ↔ Choice V U W ∧ J ⊆ U ∧ #J = 2 := by
  constructor
  · intro h
    obtain ⟨X,x,m⟩ := mem_biUnion.mp h
    obtain ⟨rfl,⟨w,k⟩,j⟩ := atSet_iff.mp m
    obtain ⟨s,v⟩ := mem_powersetCard.mp x
    exact ⟨⟨s,by rw [card_sdiff_of_subset s];omega,w,k⟩,j⟩
  rintro ⟨c,j⟩
  have z := card_sdiff_add_card_eq_card c.sub
  rw [c.four] at z
  exact mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨c.sub,by omega⟩,
    atSet_iff.mpr ⟨rfl,⟨c.inner,c.five⟩,j⟩⟩

lemma atSet_size (U : Finset α) : #(atSet U) = (#U).choose 5 * (#U).choose 2 := by
  rw [atSet,card_image_of_injective _ (show Function.Injective (Prod.mk U :
    Finset α × Finset α → TripleSets α) from fun _ _ e => congrArg Prod.snd e),
    card_product,card_powersetCard,card_powersetCard]

theorem options_size (V : Finset α) :
    #(options V) = (#V).choose (#V-4) * ((#V-4).choose 5 * (#V-4).choose 2) := by
  have e : (powersetCard (#V-4) V : Set (Finset α)).PairwiseDisjoint atSet := by
    intro U u X x h
    apply disjoint_left.mpr
    rintro ⟨L,W,J⟩ a b
    exact h ((atSet_iff.mp a).1.trans (atSet_iff.mp b).1.symm)
  have q (U) (h : U ∈ powersetCard (#V-4) V) :
      #(atSet U) = (#V-4).choose 5 * (#V-4).choose 2 := by
    rw [atSet_size,(mem_powersetCard.mp h).2]
  rw [options,card_biUnion e,sum_congr rfl q,sum_const,smul_eq_mul,card_powersetCard]


end Frankl.PairSecondList
