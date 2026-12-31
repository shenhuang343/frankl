module

public import Frankl.ThirtyOneTerms

/-!
# From section cardinalities to normalized prices
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

variable (p : Counts V A C D R F G q x)
include p

lemma Counts.cost (hi : i ∈ V) (y : q i ≠ 23/24) :
    1/2+1/192+QuarterFC.direction V D i-tilted A F D i/2^#V-QuarterFC.excess D C G i/2^#V+
      5*(((#(G i):ℝ)-#(col C i))/2^#V)/12 ≤ q i := by
  have v : (#(col C i):ℝ)+#(withoutCol C i)=#C := by exact_mod_cast col_withoutCol C i
  unfold QuarterFC.direction tilted QuarterFC.excess
  field_simp
  linarith only [p.counted,p.charge _ hi y,v]

lemma Counts.balance :
    31/64-QuarterFC.level V D+(QuarterFC.level V D-QuarterFC.level V C) = QuarterFC.level V A ∧
      QuarterFC.level V D-(QuarterFC.level V D-QuarterFC.level V C)-15/64 = 1/4-QuarterFC.level V A := by
  have a : QuarterFC.level V A+QuarterFC.level V C=31/64 := by
    unfold QuarterFC.level
    rw [← add_div, p.counted]
    field_simp
  constructor <;> linarith only [a]

theorem Counts.terms (hj : j ∈ V) :
    Terms V j (QuarterFC.direction V D) q (fun i => QuarterFC.loss A F i/2^#V)
      (fun i => tilted A F D i/2^#V) (fun i => QuarterFC.excess D C G i/2^#V)
      (QuarterFC.level V D) (QuarterFC.direction V D j) x (QuarterFC.level V D-QuarterFC.level V C) (QuarterFC.level V D-QuarterFC.level V R) := by
  have a : (0:ℝ) < 2^#V := by positivity
  have b : 31/128 ≤ QuarterFC.level V C := by
    rw [QuarterFC.level,le_div_iff₀ a]
    linarith only [p.rich]
  obtain ⟨z,r⟩ := p.balance
  have o := upper_difference p.up hj
  dsimp only at o
  refine ⟨sub_le_sub_left (level_mono V p.up.inside) _,sub_nonneg.mpr (level_mono V p.up.up),
    ?_,by linarith only [b],by linarith only [p.own],p.ceiling,p.floor,?_,?_,?_,?_,?_,?_,?_,?_,
    fun _ v => p.up.joint v,p.up.above hj,p.up.lower p.fit hj,fun _ hi => upper_pair p.up p.fit hj hi⟩
  · rw [z,QuarterFC.level]
    positivity
  · intro i hi y
    have h := (upper_difference p.up hi).1
    linarith only [h,p.cost hi y]
  · intro y
    linarith only [o.2.1,p.cost hj y]
  · intro y
    linarith only [o.2.2,p.cost hj y]
  · intro i _
    rw [z]
    exact div_le_div_of_nonneg_right (loss_le A F i) a.le
  · exact fun _ w => div_le_div_of_nonneg_right (tilted_le p.low.toEnvelope w D) a.le
  · rw [r]
    exact p.low.series
  · intro t v
    rw [r,z]
    exact both_series p.low hj D v
  intro i hi
  rw [z]
  exact pair_tilted p.low hj hi D


end Frankl.NearQuarter
