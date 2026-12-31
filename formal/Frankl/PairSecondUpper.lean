module

public import Frankl.PairSecondParts
public import Frankl.TripleLimit

/-!
# Recognizing the upper section from five required coordinates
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

lemma sup_iff (w : W ⊆ U) :
    X ∈ QuarterMean.supersets U W ↔ W ⊆ X ∧ X ⊆ U := by
  refine ⟨fun h => QuarterMean.above h w,?_⟩
  rintro ⟨x,u⟩
  exact mem_image.mpr ⟨X \ W,mem_powerset.mpr (sdiff_subset_sdiff u Subset.rfl),
    union_sdiff_of_subset x⟩

lemma sup_fit (w : W ⊆ U) : QuarterMean.supersets U W ⊆ U.powerset :=
  fun _ x => mem_powerset.mpr ((sup_iff w).mp x).2

lemma sup_level (w : W ⊆ U) (e : #W = 5) :
    QuarterFC.level U (QuarterMean.supersets U W) = 1/32 := by
  have k := size_factor w
  rw [QuarterFC.level,QuarterMean.size_supersets w,← card_sdiff_of_subset w,k,e]
  push_cast
  field_simp
  norm_num

lemma forced_member (a : A ⊆ V.powerset) (hi : i ∈ V)
    (e : imbalance V A i = QuarterFC.level V A) (x : X ∈ A) : i ∈ X := by
  have z : QuarterFC.level (V.erase i) (face₀ (V.erase i) A) = 0 :=
    (own_level a hi).1.trans (sub_eq_zero.mpr e.symm)
  rw [QuarterFC.level,div_eq_zero_iff] at z
  have v := card_eq_zero.mp (Nat.cast_eq_zero.mp (z.resolve_right (by positivity)))
  by_contra b
  have u : X ∈ face₀ (V.erase i) A := mem_face₀.mpr ⟨subset_erase.mpr ⟨mem_powerset.mp (a x),b⟩,x⟩
  rw [v] at u
  exact notMem_empty _ u

lemma Parts.rest (t : Parts V E U W) (d : Narrow V E) :
    face₀ U E = QuarterMean.supersets U W := by
  obtain ⟨a,b⟩ := t.sizes d
  have e : QuarterFC.level U (face₀ U E) = 1/32 := by
    have x := t.support.size d.cut
    rw [a,d.size,lack] at x
    norm_num at x
    linarith only [x]
  apply equal_lack U _ (by rw [lack,lack,e,sup_level t.sub b])
  intro X x
  refine (sup_iff t.sub).mpr ⟨?_,(mem_face₀.mp x).1⟩
  intro i hi
  apply forced_member (t.support.cut d.cut).fit (t.sub hi) _ x
  rw [t.support.direction d.cut (t.sub hi),a,t.full i hi,e]
  norm_num

def upperPart (V U W : Finset α) :=
  V.powerset \ (U.powerset \ QuarterMean.supersets U W)

theorem Parts.shape (t : Parts V E U W) (d : Narrow V E) :
    E = upperPart V U W := by
  unfold upperPart
  rw [← t.rest d,← t.support.same d.cut.fit,Finset.sdiff_sdiff_eq_self d.cut.fit]


end Frankl.PairSecond
