module

public import Frankl.PairFourSupport

/-!
# The full lower section at equality
-/

@[expose] public section
namespace Frankl.PairFour
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

def Form (V : Finset α) (A : CubeFamily α) : Prop :=
  ∃ i ∈ V, ∃ J ⊆ V.erase i, #J = 2 ∧ ∃ W ⊆ V.erase i, #W = 4 ∧
    A = gate i (V.erase i) J (touch (V.erase i) W)

omit [DecidableEq α] in
lemma equal_lack (V : Finset α) (a : A ⊆ B) (h : lack V A ≤ lack V B) : A = B := by
  apply eq_of_subset_of_card_le a
  have v : QuarterFC.level V B ≤ QuarterFC.level V A := by
    unfold lack at h
    linarith only [h]
  rw [QuarterFC.level,QuarterFC.level,div_le_div_iff_of_pos_right (by positivity)] at v
  exact_mod_cast v

lemma J_fourth (j : J ⊆ V) (g : #J = 2) :
    lack V (touch V J) = 1/4 := by rw [lack,touch_level j,g];norm_num

lemma bottom_hit (w : Case V A f D U) (j : J ⊆ V.erase i)
    (t : J ⊆ V \ U) (g : #J = 2) (l : lack (V.erase i) (face₀ (V.erase i) D) = 1/4) :
    face₀ (V.erase i) D = touch (V.erase i) J := by
  apply Eq.symm
  apply equal_lack (V.erase i) _ (by rw [J_fourth j g,l])
  intro X x
  obtain ⟨b,k,y,e⟩ := touch_iff.mp x
  refine mem_face₀.mpr ⟨b,?_⟩
  by_contra h
  exact fixed_absent w.cut.fit (mem_sdiff.mp (t y)).1 (w.support.fixed k (t y))
    (mem_sdiff.mpr ⟨mem_powerset.mpr (b.trans (erase_subset ..)),h⟩) e

theorem finish (w : PairFinite.Case V A f D U) (m : i ∈ V) (j : J ⊆ V.erase i)
    (t : J ⊆ V \ U) (g : #J = 2) (l : lack (V.erase i) (face₀ (V.erase i) D) = 1/4)
    (b : Small (V.erase i) E) (x : face₁ i (V.erase i) A ⊆ E) :
    Form V A := by
  have e := bottom_hit w j t g l
  have r : A ⊆ gate i (V.erase i) J E := by
    apply (reassemble w.fit m).le.trans
    rw [gate,← e]
    exact union_subset_union (low_face_mono _ w.above) (image_mono _ x)
  have a := gate_level (notMem_erase i V) j g b.cut
  rw [insert_erase m,show 1-QuarterFC.level (V.erase i) E = 1/16 from b.size] at a
  have u : lack V A ≤ lack V (gate i (V.erase i) J E) := by
    change lack V A ≤ 1-QuarterFC.level V _
    linarith only [a,w.allowance]
  obtain ⟨W,p,q,z⟩ := b.pattern_eq
  exact ⟨i,m,J,j,g,W,p,q,by rw [equal_lack V r u,z]⟩


end Frankl.PairFour
