module

public import Frankl.PairSecondValues

/-!
# All initial choices of the three coordinate sets satisfy the strict inequality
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

lemma Choice.unit (c : Choice V U W) (h : i ∈ W) :
    imbalance V (upperPart V U W) i = 1/512 := by
  have z : mark i (QuarterMean.supersets U W) = #(QuarterMean.supersets U W) := by
    rw [mark,sum_congr rfl (fun _ x => ite_eq_left ((QuarterMean.above x c.inner).1 h))]
    simp
  rw [c.internal (c.inner h)]
  have k := sup_level c.inner c.five
  unfold imbalance QuarterFC.direction
  rw [z]
  unfold QuarterFC.level at k
  rw [k]
  norm_num

lemma Choice.balanced (c : Choice V U W) (h : i ∈ U \ W) :
    imbalance V (upperPart V U W) i = 0 := by
  have y : Set.InjOn (fun X => W ∪ X) ((U \ W).powerset : Set (Finset α)) := by
    apply card_image_iff.mp
    rw [card_powerset,card_sdiff_of_subset c.inner]
    exact QuarterMean.size_supersets c.inner
  have z : mark i (QuarterMean.supersets U W) = mark i (U \ W).powerset := by
    rw [QuarterMean.supersets,mark,mark,sum_image y]
    simp only [mem_union,(mem_sdiff.mp h).2,false_or]
  rw [c.internal (mem_sdiff.mp h).1]
  unfold imbalance QuarterFC.direction
  rw [z,cube_mark h]
  simp

lemma Choice.small (c : Choice V U W) (h : i ∈ U) :
    imbalance V (upperPart V U W) i ≤ 1/512 := by
  by_cases e : i ∈ W
  · exact (c.unit e).le
  rw [c.balanced (mem_sdiff.mpr ⟨h,e⟩)]
  norm_num

lemma Choice.parts (c : Choice V U W) : Parts V (upperPart V U W) U W := by
  refine ⟨⟨c.sub,?_,?_⟩,c.inner,fun _ h => c.unit h,fun _ h => c.balanced h⟩
  · intro i h
    linarith only [c.small h,c.volume]
  intro i h
  rw [c.external h,c.volume]

lemma Choice.boundary (c : Choice V U W) : rim V (upperPart V U W) = 129/512 := by
  have z := c.parts.total c.volume
  rw [c.four,c.five] at z
  norm_num at z
  linarith only [z]

theorem Choice.test (c : Choice V U W) (j : J ⊆ U) (e : #J = 2) :
    charge V J (upperPart V U W) < 100*lack V (upperPart V U W) := by
  have a : bonusSum V J (upperPart V U W) ≤ ∑ _ ∈ J, (1/512:ℝ) :=
    sum_le_sum fun _ h => c.small (j h)
  rw [sum_const,nsmul_eq_mul,e] at a
  norm_num at a
  rw [PairCore.charge,c.boundary,c.volume]
  linarith only [a]


end Frankl.PairSecond
