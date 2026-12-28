module

public import Frankl.LayerCases

/-!
# Upper-face budgets for the four scores
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {N h b o T : ℝ}

structure Targets (N b T : ℝ) : Prop where
  two : 2*b-T ≤ 14/125*N
  one : b-T ≤ 37/1000*N
  zero : -T ≤ 1/100*N

lemma targets_small (f : Facts N h b o T) (s : 6*h ≤ N)
    (g : N ≤ 7*h → -T ≤ 1/125*N) : Targets N b T := by
  have a := f.line 2
  have y := f.line 3
  have z := f.line 4
  have x := f.six s
  norm_num at a y z
  refine ⟨by linarith only [s,x,a,f.pos],by linarith only [s,x,y,f.pos],?_⟩
  rcases le_total N (7*h) with v|v
  · linarith only [g v,f.pos]
  linarith only [x,z,v,f.pos]

theorem targets (p : B ⊆ V.powerset) (h : Stable A B) (d : Controls V A B)
    (s : 3*#(cone V B) ≤ 2^#V) : Targets (2^#V) #B (surplus V B) := by
  rcases le_total (6*#(cone V B)) (2^#V) with l|l
  · exact targets_small (budget p h d s) (by exact_mod_cast l)
      (fun x => smaller_shadow p h d (by exact_mod_cast x) l)
  obtain ⟨γ,r,f⟩ := costs p h d l s
  have a := compare_two f r
  have b := compare_one f r
  have n : 0 < 2^#V := by positivity
  have pos : (0:ℝ) < #(cone V B) := by exact_mod_cast (show 0 < #(cone V B) by omega)
  rw [mul_assoc,ClassAverage.opposite p h.1,div_mul_cancel₀ _ pos.ne',dual_size p] at a b
  refine ⟨a,b,?_⟩
  rcases le_total (5*#(cone V B)) (2^#V) with m|m
  · linarith only [middle_shadow p h d l m,show (0:ℝ) < 2^#V by positivity]
  have q := compare_zero f r ((div_le_iff₀ pos).mpr (by exact_mod_cast m))
  rwa [mul_assoc,ClassAverage.opposite p h.1,div_mul_cancel₀ _ pos.ne'] at q


end Frankl.LevelGap
