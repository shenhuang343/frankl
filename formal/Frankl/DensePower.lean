module

public import Frankl.DenseSix

/-!
# An integer comparison for the limiting logarithmic constant
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {m w a : ℕ}

lemma log_weight (p : 0 < m) :
    log (((16:ℝ)*m)^(15*m)*2^(28*m)) =
      (15*((m:ℝ)*lg m+target*m))*log 2 + 15*m*log 5 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul (by norm_num) mp.ne']
  push_cast
  unfold target lg
  rw [log_div (by norm_num) (by norm_num)]
  have t := ln
  field_simp
  ring

lemma compare (p : 0 < m) :
    (m:ℝ)*lg m+target*m < 2*w ↔ (16*m)^(15*m)*2^(28*m) < 5^(15*m)*2^(30*w) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have c : (16*m)^(15*m)*2^(28*m) < 5^(15*m)*2^(30*w) ↔
      ((16:ℝ)*m)^(15*m)*2^(28*m) < 5^(15*m)*2^(30*w) := by norm_cast
  conv_rhs =>
    rw [c,← log_lt_log_iff (by positivity) (by positivity),log_weight p]
    rhs
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  rw [add_comm (15*(m:ℝ)*log 5),add_lt_add_iff_right,mul_lt_mul_iff_left₀ ln]
  constructor <;> intro h <;> linarith only [h]

lemma sample (p : 0 < m) (t : (16*m)^(15*m)*2^(28*m) < 5^(15*m)*2^(30*a)) (h : a ≤ w) :
    (m:ℝ)*lg m+target*m < 2*w := by
  have c := (compare (w:=a) p).mpr t
  linarith only [c,Nat.cast_le (α:=ℝ) |>.mpr h]

set_option exponentiation.threshold 2500 in
lemma initial (p : 10 ≤ m) (u : m ≤ 19) (a : 9*m ≤ 2*w+22) (b : 4*m ≤ w+5) :
    (m:ℝ)*lg m+target*m < 2*w := by
  rcases (show m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sample (a:=35) (by decide) (by decide) (by omega)
  · exact sample (a:=39) (by decide) (by decide) (by omega)
  · exact sample (a:=43) (by decide) (by decide) (by omega)
  · exact sample (a:=48) (by decide) (by decide) (by omega)
  · exact sample (a:=52) (by decide) (by decide) (by omega)
  · exact sample (a:=57) (by decide) (by decide) (by omega)
  · exact sample (a:=61) (by decide) (by decide) (by omega)
  · exact sample (a:=66) (by decide) (by decide) (by omega)
  · exact sample (a:=70) (by decide) (by decide) (by omega)
  · exact sample (a:=75) (by decide) (by decide) (by omega)

theorem dimension_six (s : Inputs α) (cl : Joined P) (r : Reduces P) (p : P ⊆ V.powerset)
    (f : #V=6) (m : 10 ≤ #P) : target/2 < ClassAverage.gap P := by
  have d := discrete cl r V
  rw [inter_eq_left.mpr p,f] at d
  apply to_gap (by omega)
  rw [← CountAll.whole_weight]
  exact initial m d.count (numerator s cl r p f) (next_integer cl r m)


theorem fifth (s : Inputs α) (cl : Joined P) (r : Reduces P) (p : P ⊆ V.powerset)
    (m : 10 ≤ #P) (hi : (2:ℝ)^#V ≤ 5*#P) : target/2 < ClassAverage.gap P := by
  have k : 6 ≤ #V := counts cl r V (by rwa [inter_eq_left.mpr p])
  rcases k.eq_or_lt with e|e
  · exact dimension_six s cl r p e.symm m
  exact one_fifth s cl r p e hi

def fifthValues (m : ℕ) : Set ℝ :=
  {z | ∃ (V : Finset ℕ) (P : CubeFamily ℕ), P ⊆ V.powerset ∧ Joined P ∧ Reduces P ∧
    10 ≤ #P ∧ (2:ℝ)^#V ≤ 5*#P ∧ m ≤ #P ∧ ClassAverage.gap P = z}

theorem fifth_glb (s : Inputs ℕ) (m : ℕ) :
    IsGLB (fifthValues m) (target/2) := by
  constructor
  · rintro _ ⟨V,P,a,c,r,p,k,_,rfl⟩
    exact (fifth s c r a p k).le
  intro x g
  apply ceiling (m+10)
  rintro _ ⟨V,P,a,c,r,_,k,u,rfl⟩
  exact g ⟨V,P,a,c,r,by omega,by linarith only [k,show (0:ℝ) ≤ #P by positivity],by omega,rfl⟩

theorem fifth_infimum (s : Inputs ℕ) (m : ℕ) :
    sInf (fifthValues m) = 14/15+lg (16/5)/2 := by
  rw [(fifth_glb s m).sInf_eq,target]
  ring

end Frankl.DenseLimit
