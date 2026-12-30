module

public import Frankl.PairDensity

/-!
# The missing fraction after closing the lower input section upwards
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

def above (V : Finset α) (A : CubeFamily α) : CubeFamily α :=
  V.powerset.filter fun X => ∃ Y ∈ A, Y ⊆ X

lemma above_cut (V : Finset α) (A : CubeFamily α) : Cut V (above V A) := by
  refine ⟨filter_subset ..,?_⟩
  intro X h j hj
  obtain ⟨x,Y,y,r⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj (mem_powerset.mp x)),
    Y,y,r.trans (subset_insert ..)⟩

lemma above_intro (a : A ⊆ V.powerset) : A ⊆ above V A :=
  fun X x => mem_filter.mpr ⟨a x,X,x,Subset.rfl⟩

lemma above_le (d : Cut V D) (a : A ⊆ D) : above V A ⊆ D := by
  intro X x
  obtain ⟨v,Y,y,z⟩ := mem_filter.mp x
  exact SingleFace.upward d.rises (a y) z (mem_powerset.mp v)

noncomputable def missingLow (V : Finset α) (A : CubeFamily α) (i : α) :=
  1-QuarterFC.level (V.erase i) (above (V.erase i) (face₀ (V.erase i) A))

lemma hull_signal (d : Cut V D) (a : A ⊆ D) (hi : i ∈ V) :
    1-QuarterFC.level V D + QuarterFC.direction V D i ≤ missingLow V A i := by
  have g : Cut (insert i (V.erase i)) D := by rwa [insert_erase hi]
  have h := level_mono (V.erase i) (above_le g.low (low_face_mono (V.erase i) a))
  unfold missingLow
  linarith only [h,(own_level d.fit hi).1]

structure Many (V : Finset α) (A : CubeFamily α) : Prop where
  fit : A ⊆ V.powerset
  density : 433/512 ≤ QuarterFC.level V A

omit [DecidableEq α] in
lemma Many.upper (w : Many V A) (a : A ⊆ D) : 1-QuarterFC.level V D ≤ 79/512 := by
  linarith only [w.density,level_mono V a]

lemma Many.parts (w : Many V A) (hi : i ∈ V) :
    missingLow V A i + missed V A i ≤ 79/256 := by
  have f : face₀ (V.erase i) A ⊆ (V.erase i).powerset := filter_subset ..
  have h := level_mono (V.erase i) (above_intro f)
  obtain ⟨l,r⟩ := own_level w.fit hi
  unfold missingLow missed
  linarith only [l,r,h,w.density]

lemma Many.all (w : Many V A) : Capped V A (79/256) := by
  intro i hi
  have h : 0 ≤ missingLow V A i := sub_nonneg.mpr (level_between (above_cut _ _).fit).2
  linarith only [h,w.parts hi]

lemma Many.room (w : Many V A) (a : A ⊆ D) (d : Cut V D) (hi : i ∈ V) :
    missed V A i ≤ 79/256-(1-QuarterFC.level V D)-QuarterFC.direction V D i := by
  linarith only [hull_signal d a hi,w.parts hi]

lemma Many.not_capped (w : Many V A) (a : A ⊆ D) (d : Cut V D)
    (h : ¬ Capped V A β) : 1-QuarterFC.level V D ≤ 79/256-β := by
  by_contra! e
  apply h
  intro i hi
  linarith only [w.room a d hi,positive d.fit d.rises hi,e]

end Frankl.PairClosure
