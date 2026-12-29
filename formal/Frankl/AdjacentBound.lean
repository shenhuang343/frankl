module

public import Frankl.AdjacentRows

/-!
# Summing the sparse increments down to the two selected faces
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {k : ℕ}

omit [DecidableEq α] in
lemma scale (p : 0 < #P) : ∃ k : ℕ, 2*(#P:ℝ) ≤ 2^k ∧ (2:ℝ)^k ≤ 4*#P := by
  let j := Nat.log 2 (2*#P)
  have u : 2^j ≤ 2*#P := Nat.pow_log_le_self _ (by omega)
  have v : 2*#P < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨j+1,by exact_mod_cast v.le,?_⟩
  rw [pow_succ]
  exact_mod_cast (show 2^j*2 ≤ 4*#P by omega)

lemma width (f : QuarterMean.Rule α) (cl : Joined P) (r : Strict P)
    (a : P ⊆ V.powerset) (m : 5 ≤ #P) (d : (2:ℝ)^k ≤ 4*#P) : k+2 ≤ #V := by
  have t := max_trace r V
  have g (X : Finset α) (x : X ∈ P) : (#(X ∩ V):ℝ) = #X := by
    rw [inter_eq_left.mpr (mem_powerset.mp (a x))]
  rw [sum_congr rfl g] at t
  have z := QuarterMean.strict_total f cl r m
  unfold AverageGap.mass at z
  have p : 0 < (#P:ℝ) := by exact_mod_cast (show 0 < #P by omega)
  have u := monotone (by positivity : 0 < (2:ℝ)^k/(#P:ℝ)) ((div_le_iff₀ p).mpr d)
  rw [log_width _ p] at u
  have y := log_dyadic 2
  norm_num at y
  by_contra! h
  have s : (#V:ℝ) ≤ k+1 := by exact_mod_cast (show #V ≤ k+1 by omega)
  linarith only [z,t,mul_le_mul_of_nonneg_right
    (show (#V:ℝ)-lg #P ≤ 3 by linarith only [s,u,y]) p.le,p]

theorem selected (f : Inputs α) (cl : Joined P) (r : Strict P) (m : 31 ≤ #P)
    (lo : 2*(#P:ℝ) ≤ 2^k) (hi : (2:ℝ)^k ≤ 4*#P)
    (e : #U = k+2) : deficit (P ∩ U.powerset) < #P/3 := by
  obtain ⟨W,j,h,g,t⟩ := column_step (V:=U) f cl r (by omega)
  obtain ⟨V,i,a,b,s⟩ := column_step (V:=W) f cl r (by omega)
  have w : (2:ℝ)^#W = 2*2^#V := by rw [← b,pow_succ,mul_comm]
  rw [w] at t
  have l : #V=k := by omega
  have p : 31 ≤ (#P:ℝ) := by exact_mod_cast m
  exact triple_limit f.earlier cl r p (by rw [l];exact lo) (by rw [l];exact hi)
    a h w rfl rfl rfl s t

theorem root_gap (f : Inputs α) (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) :
    (#P:ℝ)*lg #P+11/3*#P < 2*AverageGap.mass P := by
  have q := short_columns cl r m
  obtain ⟨k,l,h⟩ := scale (P:=P) (by omega)
  have red : Reduces P := fun _ => fails_stop cl r
  obtain ⟨V,_,p⟩ := top_row cl (by omega)
  have v := width f.earlier cl r p m h
  have d : 16*(#P:ℝ) ≤ (2:ℝ)^(k+2+1) := by
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [l]
  obtain ⟨U,y,z⟩ := descend cl red f.rates.far (by norm_num) V v d
  rw [inter_eq_left.mpr p] at z
  have t := selected f cl r q l h y
  unfold deficit SignedGap.gap at t
  unfold SignedGap.gap at z
  linarith only [t,z]


end Frankl.AdjacentGap
