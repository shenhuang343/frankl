module

public import Frankl.QuadSystem

/-!
# An improved rational average degree condition for quadruples
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma quad_valid : quad.Valid := by
  obtain ⟨a,b,c,d,e,f,g,_⟩ := quad_coefficients
  constructor
  · norm_num [quad]
  · norm_num [quad]
  · intro s h
    rcases h with rfl|rfl
    · exact ⟨0,by norm_num [Plan.t,quad]⟩
    exact ⟨1,by norm_num [Plan.t,quad]⟩
  · rintro u ⟨n,rfl⟩
    exact ⟨1+(3-1)*n,by simp only [quad,Plan.L];push_cast;ring⟩
  · intro s h
    rcases h with rfl|rfl
    · rw [c,b];norm_num
    rw [d,b];norm_num
  · rw [a];norm_num [quad]
  · rw [a,f];norm_num [quad]
  · rw [f,e];norm_num [quad]
  rw [d,c]
  norm_num [quad]

theorem quadruple (n : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (u : Uniform P 3) (m : 41582595066* #V ≤ 18359860091*(4* #P)) : FC V P := by
  obtain ⟨_,_,_,_,_,_,g,b⟩ := quad_coefficients
  have t : 41582595066*(#V:ℝ) ≤ 18359860091*(4*(#P:ℝ)) := by exact_mod_cast m
  apply quad_test n p l u quad_valid
  rw [g,b]
  linarith only [t]

theorem simple_quadruple (n : V.Nonempty) (p : P ⊆ V.powerset) (l : SimpleLinks V P)
    (u : Uniform P 3) (m : 419* #V ≤ 740* #P) : FC V P := by
  exact quadruple n p l u (by omega)


end Frankl.FourLevels
