module

public import Frankl.PairSecondNecessary

/-!
# Density and coordinate values in the explicit upper sections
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

lemma upper_iff (w : W ⊆ U) :
    X ∈ upperPart V U W ↔ X ⊆ V ∧ (X ⊆ U → W ⊆ X) := by
  simp only [upperPart,mem_sdiff,mem_powerset,sup_iff w]
  tauto

structure Choice (V U W : Finset α) : Prop where
  sub : U ⊆ V
  four : #(V \ U) = 4
  inner : W ⊆ U
  five : #W = 5

lemma Choice.cut (c : Choice V U W) : Cut V (upperPart V U W) := by
  refine ⟨sdiff_subset,?_⟩
  intro X x i hi
  obtain ⟨a,b⟩ := (upper_iff c.inner).mp x
  exact (upper_iff c.inner).mpr ⟨insert_subset hi a,fun h =>
    (b ((subset_insert ..).trans h)).trans (subset_insert ..)⟩

lemma Choice.power (c : Choice V U W) : (2:ℝ)^#V = 16*2^#U := by
  rw [show (16:ℝ) = 2^#(V \ U) by rw [c.four];norm_num,← pow_add,
    card_sdiff_add_card_eq_card c.sub]

lemma Choice.missing (c : Choice V U W) :
    V.powerset \ upperPart V U W = U.powerset \ QuarterMean.supersets U W :=
  Finset.sdiff_sdiff_eq_self (sdiff_subset.trans (powerset_mono.mpr c.sub))

lemma Choice.volume (c : Choice V U W) : lack V (upperPart V U W) = 31/512 := by
  have t := missing_count c.cut.fit
  rw [c.missing,missing_count (sup_fit c.inner),lack,sup_level c.inner c.five,c.power] at t
  apply mul_right_cancel₀ (show (2:ℝ)^#U ≠ 0 by positivity)
  linarith only [t]

lemma Choice.internal (c : Choice V U W) (h : i ∈ U) :
    imbalance V (upperPart V U W) i = imbalance U (QuarterMean.supersets U W) i/16 := by
  have g := missing_mark c.cut.fit (c.sub h)
  rw [c.missing,missing_mark (sup_fit c.inner) h,neg_inj] at g
  unfold imbalance QuarterFC.direction
  rw [g,c.power]
  ring

lemma Choice.external (c : Choice V U W) (h : i ∈ V \ U) :
    imbalance V (upperPart V U W) i = 31/512 := by
  have g := (sections c.cut.fit (mem_sdiff.mp h).1).2
  have e : face₁ i (V.erase i) (upperPart V U W) = (V.erase i).powerset := by
    apply Subset.antisymm (filter_subset ..)
    intro X x
    have b := mem_powerset.mp x
    exact mem_face₁.mpr ⟨b,(upper_iff c.inner).mpr
      ⟨insert_subset (mem_sdiff.mp h).1 (b.trans (erase_subset ..)),
        fun z => ((mem_sdiff.mp h).2 (z (mem_insert_self ..))).elim⟩⟩
  rw [e,lack_cube,c.volume] at g
  linarith only [g]


end Frankl.PairSecond
