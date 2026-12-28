module

public import Frankl.LevelSegments

/-!
# Comparison of nested levels with one sixth of the cube
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b r t u v ρ : ℝ}

def Narrow (V : Finset α) (A : CubeFamily α) (t : ℝ) :=
  6*#{X ∈ V.powerset | t < w A X} ≤ 2^#V

def Wide (V : Finset α) (A : CubeFamily α) (t : ℝ) :=
  2^#V ≤ 6*#(level V A t)

lemma alternate (V : Finset α) (A : CubeFamily α) (u : ℝ) :
    Wide V A u ∨ Narrow V A u := by
  have s : (V.powerset.filter fun X => u < w A X) ⊆ level V A u := by
    intro X x
    exact mem_filter.mpr ⟨(mem_filter.mp x).1,(mem_filter.mp x).2.le⟩
  have h := card_le_card s
  unfold Wide Narrow
  omega

lemma next_height (V : Finset α) (A : CubeFamily α) {n : ℕ} (p : 0 < n) :
    Wide V A (1/n) ∨ Narrow V A (1/((n:ℝ)+1)) := by
  have s : (V.powerset.filter fun X => 1/((n:ℝ)+1) < w A X) ⊆ level V A (1/n) := by
    intro X x
    obtain ⟨h,f⟩ := mem_filter.mp x
    refine mem_filter.mpr ⟨h,?_⟩
    by_cases c : ∃ Z ∈ A, X ∈ gens A Z
    · obtain ⟨Z,z,g⟩ := c
      have v : (0:ℝ) < #(gens A Z) := by exact_mod_cast gen_pos A Z
      rw [value z g] at f ⊢
      have u := (one_div_lt_one_div (by positivity) v).mp f
      have d : #(gens A Z) < n+1 := by exact_mod_cast u
      exact one_div_le_one_div_of_le v (by exact_mod_cast (show #(gens A Z) ≤ n by omega))
    rw [absent c] at f
    exact False.elim ((by positivity : (0:ℝ) < 1/((n:ℝ)+1)).not_ge f.le)
  have h := card_le_card s
  unfold Wide Narrow
  omega

lemma plain (c : Closed A) (p : Expands #V #(domain A) ρ) (sa : 0 ≤ a) (b : ℝ) :
    ExpandsOn V A a b ρ 0 := by
  intro t x _
  rw [add_zero]
  exact p _ (card_le_card (upper_level (V:=V) c (sa.trans_lt x)).2)

lemma steep (x : Narrow V A u) (h : u ≤ a) (b : ℝ) :
    ExpandsOn V A a b 3 0 := by
  intro t y _
  have m : level V A t ⊆ V.powerset.filter fun X => u < w A X := by
    intro X q
    exact mem_filter.mpr ⟨(mem_filter.mp q).1,
      (h.trans_lt y).trans_le (mem_filter.mp q).2⟩
  have d := sixth ((Nat.mul_le_mul_left _ (card_le_card m)).trans x)
  unfold phi at d
  rw [add_zero]
  exact_mod_cast (show 3*#(level V A t)+2*Frankl.F #(level V A t) ≤ #V*#(level V A t) by omega)

lemma flat (c : Closed A) (x : Wide V A v) (h : b ≤ v) (sa : 0 ≤ a)
    (k : 3*#(domain A) ≤ 2^#V) :
    ExpandsOn V A a b 0 (2^#V/2) := by
  intro t y z
  have m : level V A v ⊆ level V A t := by
    intro X q
    exact mem_filter.mpr ⟨(mem_filter.mp q).1,(z.trans h).trans (mem_filter.mp q).2⟩
  have l := x.trans (Nat.mul_le_mul_left _ (card_le_card m))
  have g := (Nat.mul_le_mul_left 3 (card_le_card (upper_level (V:=V) c (sa.trans_lt y)).2)).trans k
  have d := plateau l (g.trans (by omega))
  unfold phi at d
  rw [show (2:ℤ)^#V = ↑(2^#V:ℕ) by norm_cast] at d
  have w : (2:ℝ)^#V+4*Frankl.F #(level V A t) ≤ 2*((#V:ℝ)*#(level V A t)) := by
    exact_mod_cast (show 2^#V+4*Frankl.F #(level V A t) ≤ 2*(#V*#(level V A t)) by omega)
  linarith only [w]


end Frankl.LevelGap
