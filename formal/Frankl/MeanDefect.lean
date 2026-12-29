module

public import Frankl.SharpGlobal

/-!
# A quantitative form of the internal mean gap
-/

@[expose] public section
namespace Frankl.MeanStability
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def defect (m w : ℝ) := 2*w-m*lg m-DenseLimit.target*m

def Above (m w : ℝ) := m*lg m+709/200*m ≤ 2*w

def Near (M m a w : ℝ) := m-a+|a-5/16*M| < 6000*defect m w

def Concentrated (P : CubeFamily α) (V : Finset α) :=
  ∃ U ⊆ V, Near (2^#U) #P #(P ∩ U.powerset) (AverageGap.mass P)

lemma price : DenseLimit.target+1/5800 ≤ 709/200 := by
  have h := log_le_log (by positivity) (by norm_num : (16/5:ℝ)^87 ≤ 2^146)
  rw [log_pow,log_pow] at h
  push_cast at h
  have e : lg (16/5) ≤ 146/87 := (div_le_iff₀ ln).mpr (by linarith only [h])
  unfold DenseLimit.target
  linarith only [e]

variable {M m a b w v x : ℝ}

lemma near_iff : Near M m a w ↔
    m-5/16*M < 6000*defect m w ∧ m-2*a+5/16*M < 6000*defect m w := by
  unfold Near
  rw [← lt_sub_iff_add_lt',abs_lt]
  constructor <;> intro t <;> constructor <;> linarith only [t.1,t.2]

lemma no_cost (p : 10 ≤ m) (h : m/5800 ≤ defect m w) (n : 0 ≤ a) :
    Near 1 m a w := by
  apply near_iff.mpr
  constructor <;> linarith only [h,p,n]

lemma Above.deficit (h : Above m w) (p : 0 ≤ m) : m/5800 ≤ defect m w := by
  unfold defect
  unfold Above at h
  linarith only [h,mul_le_mul_of_nonneg_right price p]

lemma trivial_case (p : 10 ≤ #P) (h : Above #P (AverageGap.mass P)) :
    Concentrated P V := by
  refine ⟨∅,empty_subset _,?_⟩
  rw [card_empty,pow_zero]
  exact no_cost (by exact_mod_cast p) (h.deficit (by positivity)) (by positivity)

lemma paid (v0 : Near M a x v) (q : 0 ≤ b)
    (inc : (a+b)*lg (a+b)-a*lg a+709/200*b ≤ 2*(w-v)) :
    Near M (a+b) x w := by
  unfold Near defect at v0 ⊢
  linarith only [v0,q,inc,mul_le_mul_of_nonneg_right price q]


end Frankl.MeanStability
