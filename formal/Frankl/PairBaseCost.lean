module

public import Frankl.PairAccount

/-!
# The two costs on a face with at least seven eighths of its rows
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ}

structure Rich (V : Finset α) (A : CubeFamily α) (f : α → ℝ) : Prop where
  fit : A ⊆ V.powerset
  weight : 7/8 ≤ QuarterFC.level V A
  own : ∀ i ∈ V, f i = 6+16*QuarterFC.level (V.erase i) (face₁ i (V.erase i) A)

lemma low_face_mono (V : Finset α) (a : A ⊆ B) : face₀ V A ⊆ face₀ V B := fun _ x =>
  mem_face₀.mpr ⟨(mem_face₀.mp x).1,a (mem_face₀.mp x).2⟩

lemma Rich.prices (w : Rich V A f) (hi : i ∈ V) :
    3/4 ≤ QuarterFC.level (V.erase i) (face₁ i (V.erase i) A) ∧ 18 ≤ f i ∧ f i ≤ 22 := by
  obtain ⟨l,b⟩ := own_level w.fit hi
  have u := (level_between (P:=face₀ (V.erase i) A) (V:=V.erase i) (filter_subset ..)).2
  have v := (level_between (P:=face₁ i (V.erase i) A) (V:=V.erase i) (filter_subset ..)).2
  refine ⟨?_,?_,?_⟩ <;> linarith only [l,b,w.weight,w.own i hi,u,v]

lemma Rich.minimum (w : Rich V A f) (i) (hi : i ∈ V) : 18 ≤ f i := (w.prices hi).2.1

lemma Rich.signal (w : Rich V A f) (a : A ⊆ D) (d : D ⊆ V.powerset) (i) (hi : i ∈ V) :
    (18+16*(1-QuarterFC.level V D))+16*QuarterFC.direction V D i ≤ f i := by
  have m := level_mono (V.erase i) (low_face_mono (V.erase i) a)
  obtain ⟨l,u⟩ := own_level w.fit hi
  have v := (own_level d hi).1
  linarith only [w.own i hi,w.weight,l,u,v,m]

theorem Rich.payment (w : Rich V A f) (a : A ⊆ D) (d : D ⊆ V.powerset) (r : Rising V D) :
    66*(1-QuarterFC.level V D) ≤ cash V D f := by
  have v := gradient d r
  have m := level_mono V a
  refine core_bill (sub_nonneg.mpr (level_between d).2) (by linarith only [w.weight,m])
    ?_ (floor_cash d r w.minimum) (linear_cash d r (w.signal a d))
  rwa [reflect]

theorem Rich.member (w : Rich V A f) (hi : i ∈ V) (l : face₁ i (V.erase i) A ⊆ D) :
    1-QuarterFC.level (V.erase i) D ≤ 1/4 ∧
    f i ≤ 22-16*(1-QuarterFC.level (V.erase i) D) := by
  have v := level_mono (V.erase i) l
  have g := (w.prices hi).1
  constructor <;> linarith only [v,g,w.own i hi]

end Frankl.PairFC
