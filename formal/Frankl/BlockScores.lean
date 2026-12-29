module

public import Frankl.BlockLevels
public import Frankl.FirstCorner

/-!
# Three score estimates for two nested faces
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma six_steps {n k : ℕ} (s : 64*k ≤ 2^n) :
    6*k+2*Frankl.F k ≤ n*k := by
  rcases lt_or_ge n 6 with v|v
  · have u : 2^n ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show k = 0 by omega]
    simp
  have h : k ≤ 2^(n-6) := by
    rw [← Nat.sub_add_cancel v,pow_add] at s
    norm_num at s
    omega
  have q := StopProfile.weak _ _ h
  rw [← Nat.sub_add_cancel v,Nat.add_mul]
  omega

lemma tiny (p : B ⊆ V.powerset) (c : Joined B)
    (s : 64*#(cone V B) ≤ 2^#V)
    (z : (#(cone V B):ℝ) ≤ 25*#(FullRows.inside V B)) :
    7/5*(#B:ℝ) ≤ surplus V B := by
  have f : Expands #V #(cone V B) 6 := by
    intro j t
    exact_mod_cast six_steps ((Nat.mul_le_mul_left 64 t).trans s)
  have u : (#(FullRows.inside V B):ℝ) ≤ #B := by exact_mod_cast card_le_card FullRows.sub
  have e := cost_linear p c 4
  norm_num at e
  linarith only [real_bound p c f,e,z,u,show 0 ≤ (#B:ℝ) by positivity]

lemma large_first (p : B ⊆ V.powerset) (c : Stable A B) (s : 3*#(cone V B) ≤ 2^#V)
    (d : 115/1000*(2:ℝ)^#V ≤ #(FullRows.inside V B)) :
    217/100*(#B:ℝ)-surplus V B ≤ 73/800*2^#V := by
  have f : 3*(#(cone V B):ℝ) ≤ 2^#V := by exact_mod_cast s
  obtain ⟨u,v⟩ := both p c.1 s
  have w := nested p c s
  rcases le_total (2^#V:ℝ) (4*#(FullRows.inside V B)) with z|z
  · linarith only [u,v,z,f]
  rw [min_def] at w
  split at w <;> linarith only [f,v,w,z,d]

lemma cross_volume (p : B ⊆ V.powerset) (c : Stable A B)
    {t : ℝ} (m : t*2^#V ≤ #(small V A 2)) :
    t*#(cone V B) ≤ #(small V B 2) := by
  have e : (#(small V A 2):ℝ)*#(cone V B) ≤ #(small V B 2)*2^#V :=
    by exact_mod_cast transfer c p 2
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^#V)
  linarith only [e,mul_le_mul_of_nonneg_right m (show 0 ≤ (#(cone V B):ℝ) by positivity)]


end Frankl.SmallBlocks
