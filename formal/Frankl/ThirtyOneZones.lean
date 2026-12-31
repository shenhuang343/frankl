module

public import Frankl.ThirtyOneConsequences
public import Frankl.ThirtyOneZone01
public import Frankl.ThirtyOneZone02
public import Frankl.ThirtyOneZone03
public import Frankl.ThirtyOneZone11
public import Frankl.ThirtyOneZone12
public import Frankl.ThirtyOneZone13
public import Frankl.ThirtyOneZone21
public import Frankl.ThirtyOneZone22
public import Frankl.ThirtyOneZone23
public import Frankl.ThirtyOneZone24

/-!
# Excluding a failed test in every range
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

variable (p : Allocated V j g q L B₀ μ A₀ U₀ h d e s T x m l)
include p

lemma Allocated.first_range (v : 1*e ≤ s-d) (w : s-d ≤ 2*e) : False := by
  obtain ⟨a,b,h,n⟩ := first_estimates p.toPeak p.regular v w
  have l := p.sheet
  have c := p.remainder (shrink_first p.toPeak v w)
  have o := p.average (k:=1) (by decide) (by decide) (by norm_num; exact p.ranges.2.2)
  norm_num at o
  rcases le_total d (1/4) with a|a
  · exact block01 l h n c o (p.smaller (by linarith only [a])) (sub_nonneg.mpr p.ranges.1)
      p.base.drange.1 a
  have r : 0 ≤ (1/2-d)-e := by linarith only [p.ranges.2.1]
  rcases le_total d (5/16) with b|b
  · exact block11 l h n c o (p.smaller b) r a b
  exact block21 l h n c o (p.bigger b) r b p.base.drange.2.2.2

lemma Allocated.next_range (v : 2*e ≤ s-d) (w : s-d ≤ 3*e) : False := by
  obtain ⟨a,b,h,n⟩ := next_estimates p.toPeak p.regular v w
  have l := p.sheet
  have c := p.remainder (shrink_next p.toPeak v w)
  have o := p.average (k:=2) (by decide) (by decide) (by norm_num; exact v)
  norm_num at o
  rcases le_total d (1/4) with a|a
  · exact block02 l h n c o (p.smaller (by linarith only [a])) (sub_nonneg.mpr p.ranges.1)
      p.base.drange.1 a
  have r : 0 ≤ (1/2-d)-e := by linarith only [p.ranges.2.1]
  rcases le_total d (5/16) with b|b
  · exact block12 l h n c o (p.smaller b) r a b
  exact block22 l h n c o (p.bigger b) r b p.base.drange.2.2.2

lemma Allocated.last_range (v : 3*e ≤ s-d) : False := by
  obtain ⟨a,h,n,o⟩ := last_estimates p.toPeak p.regular v p.range_s.1 p.ranges.1
  have l := p.sheet
  have c := p.average (k:=3) (by decide) (by decide) (by norm_num; exact v)
  norm_num at c
  rcases le_total d (1/4) with a|a
  · exact block03 l h n c o (p.smaller (by linarith only [a])) (sub_nonneg.mpr p.ranges.1)
      p.base.drange.1 a
  have r : 0 ≤ (1/2-d)-e := by linarith only [p.ranges.2.1]
  rcases le_total d (5/16) with b|b
  · exact block13 l h n c o (p.smaller b) r a b
  rcases le_total s (3/4) with u|u
  · exact block23 l h n c o (p.bigger b) r (sub_nonneg.mpr u) b p.base.drange.2.2.2
  exact block24 l h n c o (p.bigger b) r (sub_nonneg.mpr u) b p.base.drange.2.2.2

theorem Allocated.impossible : False := by
  rcases le_total (s-d) (2*e) with h|h
  · exact p.first_range (by linarith only [p.ranges.2.2]) h
  rcases le_total (s-d) (3*e) with v|v
  · exact p.next_range h v
  exact p.last_range v


end Frankl.NearQuarter
