module

public import Frankl.ThirdCorners

/-!
# The full binary boundary on the upper half of the height interval
-/

@[expose] public section
namespace Frankl.SharpGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r : ℝ}

lemma same_top (p : C ⊆ V.powerset) (q : 1/2 < r) (l : r ≤ 1) :
    LevelGap.level V C r = singles C := by
  rw [← one_level p]
  apply Subset.antisymm
  · intro X t
    obtain ⟨s,u⟩ := mem_filter.mp t
    refine mem_filter.mpr ⟨s,?_⟩
    by_cases h : ∃ Y ∈ C, X ∈ gens C Y
    · obtain ⟨Y,y,g⟩ := h
      rw [value y g] at u ⊢
      have a : (0:ℝ) < #(gens C Y) := by exact_mod_cast gen_pos C Y
      have f := (one_div_lt_one_div (by norm_num) a).mp (q.trans_le u)
      have z : #(gens C Y) < 2 := by exact_mod_cast f
      have b := gen_pos C Y
      rw [show #(gens C Y)=1 by omega]
      norm_num
    rw [absent h] at u
    linarith only [u,q]
  intro X t
  obtain ⟨s,u⟩ := mem_filter.mp t
  exact mem_filter.mpr ⟨s,l.trans u⟩

lemma full (c : Closed C) (p : C ⊆ V.powerset) (d : 3*#(domain C) ≤ 2^#V)
    {v : ℝ} (q : v + 2*Frankl.F #(singles C) ≤ (#V:ℝ)*#(singles C)) :
    2*(#C:ℝ) - #(singles C) + v/2 ≤ change V C 1 := by
  have g : Expands #V #(domain C) 2 := by
    intro k h
    exact_mod_cast small_levels d _ h
  have a := single c p g (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [(top_height C).2] at a
  have h : ExpandsOn V C (1/2) 1 0 v := by
    intro t e u
    rw [same_top p e u,zero_mul,zero_add]
    exact q
  have s := across c p (by norm_num) (by norm_num) h
  change _ ≤ change V C 1 - change V C (1/2) at s
  linarith only [a,s]

theorem boundary (c : Closed C) (p : C ⊆ V.powerset) (d : 3*#(domain C) ≤ 2^#V) (i : ℕ) :
    EitherLine i (2^#V) #(singles C)
      (2*(change V C 1 - 2*#C + #(singles C))) := by
  have m := (upper_level (V:=V) c (by norm_num : (0:ℝ) < 1)).2
  change LevelGap.level V C 1 ⊆ domain C at m
  rw [one_level p] at m
  rcases corner_bound i ((Nat.mul_le_mul_left 3 (card_le_card m)).trans d) with h|h
  · left
    linarith only [full c p d h]
  right
  linarith only [full c p d h]



variable {N y b T H L c : ℝ}

lemma cost_shift (i : ℕ) (h : EitherLine i N y (2*(L-2*b+y)))
    (u : 2*b ≤ H+y) (e : L-c ≤ T) (q : 2*c+y ≤ H) :
    5*b-T ≤ 2*H+step i*N ∨ 2*b-T ≤ (H-step (i+1)*N)/2 := by
  rcases h with h|h
  · left
    linarith only [h,u,e,q]
  right
  linarith only [h,e,q]

theorem dichotomy (p : B ⊆ V.powerset) (c : Stable A B) (d : 3*#(cone V B) ≤ 2^#V)
    (i : ℕ) :
    5*(#B:ℝ)-surplus V B ≤ 2*#(cone V B)+step i*2^#V ∨
    2*(#B:ℝ)-surplus V B ≤ (#(cone V B)-step (i+1)*2^#V)/2 := by
  have h := boundary (dual_closed V c.1) (dual_cube V B)
    (by rwa [ClassAverage.opposite p c.1]) i
  rw [dual_size p,number_singles p c.1] at h
  exact cost_shift i h (both p c.1 d).2 (original_charge p c) (dual_half p c.1)


end Frankl.SharpGap
