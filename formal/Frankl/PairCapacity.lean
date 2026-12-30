module

public import Frankl.PairTransfer

/-!
# Relating every principal cut to all conditional missing fractions
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

structure Plenty (V : Finset α) (A : CubeFamily α) : Prop where
  fit : A ⊆ V.powerset
  weight : 217/256 ≤ QuarterFC.level V A

def Capped (V : Finset α) (A : CubeFamily α) (b : ℝ) :=
  ∀ i ∈ V, missed V A i ≤ b

omit [DecidableEq α] in
lemma Plenty.upper (w : Plenty V A) (a : A ⊆ D) :
    1-QuarterFC.level V D ≤ 39/256 := by
  linarith only [w.weight,level_mono V a]

lemma Plenty.capacity (w : Plenty V A) : Capped V A (39/128) := by
  intro i hi
  obtain ⟨l,b⟩ := own_level w.fit hi
  have u := (level_between (P:=face₀ (V.erase i) A) (V:=V.erase i) (filter_subset ..)).2
  unfold missed
  linarith only [l,b,w.weight,u]

lemma Plenty.room (w : Plenty V A) (a : A ⊆ D) (d : Cut V D) (hi : i ∈ V) :
    missed V A i ≤ 39/128-(1-QuarterFC.level V D)-QuarterFC.direction V D i := by
  have m := level_mono (V.erase i) (low_face_mono (V.erase i) a)
  obtain ⟨l,u⟩ := own_level w.fit hi
  have v := (own_level d.fit hi).1
  unfold missed
  linarith only [w.weight,l,u,v,m]

lemma Plenty.not_capped (w : Plenty V A) (a : A ⊆ D) (d : Cut V D)
    (h : ¬ Capped V A β) : 1-QuarterFC.level V D ≤ 39/128-β := by
  by_contra! e
  apply h
  intro i hi
  linarith only [w.room a d hi,positive d.fit d.rises hi,e]

lemma space_max (d : Cut V D) (i) (hi : i ∈ V) :
    QuarterFC.direction V D i ≤ 1-QuarterFC.level V D := by
  have u := (level_between (P:=face₁ i (V.erase i) D) (V:=V.erase i) (filter_subset ..)).2
  linarith only [(own_level d.fit hi).2,u]

lemma cover_energy (d : Cut V D) :
    energy (1-QuarterFC.level V D) ≤ rim V D + square V D := by
  rw [symmetric (level_between d.fit).1 (level_between d.fit).2]
  exact grid_estimate d.fit d.rises

lemma lower_line_sum (d : Cut V D)
    (l : ∀ i ∈ V, x+t*QuarterFC.direction V D i ≤ f i) :
    x*rim V D + t*square V D ≤ cash V D f := by
  rw [← one_mul (cash V D f)]
  exact payment_total d.fit d.rises (fun i hi => by rw [one_mul];exact l i hi)

end Frankl.PairLimit
