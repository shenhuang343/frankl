module

public import Frankl.PentagonGains

/-!
# Boundary alternatives in the absence of a common mark
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α}

lemma Spread.range (v : Spread V D) :
    (1 ≤ #(rankRows D 2) → 9 + #(rankRows D 2) ≤ #D) ∧
    (2 ≤ #(rankRows D 2) → 11 + #(rankRows D 2) ≤ #D) ∧
    (3 ≤ #(rankRows D 2) → 12 + #(rankRows D 2) ≤ #D) := by
  have t := v.levels
  refine ⟨fun a => ?_,fun a => ?_,fun a => ?_⟩ <;>
    have u := v.implied a <;> norm_num [repeats] at u <;> omega

lemma Spread.lower (v : Spread V D) {k : ℕ} (d : k+2*#(rankRows D 2) ≤ #D+14) :
    (k:ℝ) ≤ total V D := by
  have a : (k:ℝ)+2*#(rankRows D 2) ≤ #D+14 := by exact_mod_cast d
  linarith only [a,v.boundary]

theorem Spread.early (v : Spread V D) (h : #D ≤ 12) :
    (#D=9 ∧ 23 ≤ total V D) ∨
    (10 ≤ #D ∧ 24 ≤ total V D) ∨
    (10 ≤ #D ∧ #D ≤ 11 ∧ (#D:ℝ)+12 ≤ total V D ∧ 1 ≤ #(rankRows D 2)) := by
  have l := v.low
  obtain ⟨a,b,_⟩ := v.range
  by_cases m : #D=9
  · exact Or.inl ⟨m,by exact_mod_cast v.lower (k:=23) (by omega)⟩
  right
  by_cases n : 24+2*#(rankRows D 2) ≤ #D+14
  · exact Or.inl ⟨by omega,by exact_mod_cast v.lower n⟩
  have e := v.lower (k:=#D+12) (by omega)
  push_cast at e
  exact Or.inr ⟨by omega,by omega,e,by omega⟩

theorem Spread.thirteen (v : Spread V D) (h : #D = 13) :
    25 ≤ total V D ∨ 23 ≤ total V D ∧ ∃ i ∈ V, 12 ≤ #(col D i) := by
  obtain ⟨_,_,a⟩ := v.range
  by_cases t : 2 ≤ #(rankRows D 2)
  · exact Or.inr ⟨by exact_mod_cast v.lower (k:=23) (by omega),v.double h t⟩
  exact Or.inl (by exact_mod_cast v.lower (k:=25) (by omega))

theorem Spread.late (v : Spread V D) (h : 14 ≤ #D) :
    38 - (#D:ℝ) ≤ total V D := by
  obtain ⟨_,_,a⟩ := v.range
  have u : 12+#(rankRows D 2) ≤ #D := by omega
  have k : 12+(#(rankRows D 2):ℝ) ≤ #D := by exact_mod_cast u
  linarith only [k,v.boundary]

theorem CutFive.reflect (v : CutFive V D) (h : #D = 17) (s : total V D < 20) :
    ∃ i ∈ V, mark i D = 15 := by
  have z := complement_size v.fit
  rw [v.size,h] at z
  have n : #(model V D)=15 := by omega
  have y : CutFive V (model V D) :=
    ⟨v.size,SingleFace.fit,rising_model v.fit v.up,by omega⟩
  have x : total V (model V D) = total V D :=
    sum_congr rfl fun _ w => model_mark v.fit w
  by_contra! g
  have a : Spread V (model V D) := ⟨y,by omega,fun i hi => by
    rw [model_mark v.fit hi,n]
    simpa using g i hi⟩
  have k := a.late (by omega)
  rw [n,x] at k
  push_cast at k
  linarith only [k,s]

end Frankl.EndpointFC
