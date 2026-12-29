module

public import Frankl.MeanDefect

/-!
# The excess over the three supporting lines
-/

@[expose] public section
namespace Frankl.MeanStability
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n : ℕ} {m w d q l t u v a c : ℝ}

lemma gain (pos : 0 < m) (left : 0 < l) (between : l < t)
    (low : l*m ≤ 2^n) (high : 2^n ≤ t*m)
    (lg₁ : u ≤ lg l) (lg₂ : v ≤ lg t)
    (first : (d+a)*l ≤ u+(q-DenseLimit.target+a*c))
    (last : (d+a)*t ≤ v+(q-DenseLimit.target+a*c)) :
    (d*2^n-((n:ℝ)*m-2*w+q*m))+a*(2^n-c*m) ≤ defect m w := by
  unfold defect
  linarith only [line_secant pos left between low high lg₁ lg₂ first last]

lemma retain_left (lo : 3*m ≤ 2^n) (hi : 2^n ≤ 16/5*m)
    (f : (n:ℝ)*m-2*w+4*m < 2/3*2^n) :
    Near (2^n) m m w := by
  have p : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  have t := gain (d:=2/3) (q:=4) (c:=16/5) (a:=-1/3000) (w:=w)
    p (by norm_num) (by norm_num) lo hi precise.1 (le_refl (lg (16/5)))
    (by linarith only [price]) (by unfold DenseLimit.target;linarith)
  apply near_iff.mpr
  constructor <;> linarith only [t,f,hi]

lemma retain_right (lo : 16/5*m ≤ 2^n) (hi : 2^n ≤ 37/10*m)
    (f : (n:ℝ)*m-2*w+16/5*m < 5/12*2^n) :
    Near (2^n) m m w := by
  have p : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  have t := gain (d:=5/12) (q:=16/5) (c:=16/5) (a:=1/3000) (w:=w)
    p (by norm_num) (by norm_num) lo hi (le_refl (lg (16/5))) knot37
    (by unfold DenseLimit.target;linarith) (by linarith only [price])
  apply near_iff.mpr
  constructor <;> linarith only [t,f,lo]

lemma knot65 : 640/237 ≤ lg (13/2) :=
  power_lower 13 2 640 237 (by norm_num) (by decide) (by decide) (by decide +kernel)

noncomputable def reserve (n : ℕ) (m w : ℝ) :=
  23/96*2^n-((n:ℝ)*m-2*w+12/5*m)

lemma below (lo : 57/10*m ≤ 2^n) (hi : 2^n ≤ 32/5*m) :
    reserve n m w-1/5000*(2^n-32/5*m) ≤ defect m w := by
  have p : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  have t := gain (d:=23/96) (q:=12/5) (c:=32/5) (a:=-1/5000) (w:=w)
    p (by norm_num) (by norm_num) lo hi knot57 knot64.le
    (by linarith only [price]) (by unfold DenseLimit.target;linarith)
  unfold reserve
  linarith only [t]

lemma beyond (lo : 32/5*m ≤ 2^n) (hi : 2^n ≤ 13/2*m) :
    reserve n m w-23/640*(2^n-32/5*m)+9/500*(2^n-32/5*m) ≤ defect m w := by
  have p : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  have t := gain (d:=391/1920) (q:=217/100) (c:=32/5) (a:=9/500) (w:=w)
    p (by norm_num) (by norm_num) lo hi knot64.le knot65
    (by unfold DenseLimit.target;linarith) (by linarith only [price])
  unfold reserve
  linarith only [t]

lemma away (pos : 0 < m) (left : 0 < l) (between : l < t)
    (low : l*m ≤ 2^n) (high : 2^n ≤ t*m)
    (lg₁ : u ≤ lg l) (lg₂ : v ≤ lg t)
    (first : d*l ≤ u+(q-709/200)) (last : d*t ≤ v+(q-709/200))
    (line : (n:ℝ)*m-2*w+q*m ≤ d*2^n) :
    Above m w := by
  unfold Above
  linarith only [line_secant pos left between low high lg₁ lg₂ first last,line]


end Frankl.MeanStability
