module

public import Frankl.FourthAssemble
public import Frankl.FourthZone01
public import Frankl.FourthZone02
public import Frankl.FourthZone03
public import Frankl.FourthZone11
public import Frankl.FourthZone12
public import Frankl.FourthZone13
public import Frankl.FourthZone21
public import Frankl.FourthZone22
public import Frankl.FourthZone23
public import Frankl.FourthZone24

/-!
# Exhausting the ten ranges for the largest direction and remaining mass
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {g q f u L B μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

variable (p : Failure V j g q L B μ h d e s T x m l)
include p

lemma Failure.first (v : 1*e ≤ s-d) (w : s-d ≤ 2*e) : False := by
  obtain ⟨a,b,r⟩ := p.regular.first p.toPeak v w
  have z := p.data
  rcases le_total d (1/4) with l₀|l₀
  · have q₀ := p.cut.trans (min_eq_left (by linarith only [l₀]))
    rw [q₀] at z r
    exact zone01 z r (p.medium (by linarith only [l₀]) p.range_s.1) p.drange.1 l₀
  have q₀ := p.cut.trans (min_eq_right (by linarith only [l₀]))
  rw [q₀] at z r
  rcases le_total d (1/3) with l₁|l₁
  · exact zone11 z r (p.medium l₁ p.range_s.1) l₀ l₁
  have y := (p.extra l₁).first p.toPeak v w
  rw [q₀] at y
  exact zone21 z r y l₁ p.drange.2.2.2

lemma Failure.next (v : 2*e ≤ s-d) (w : s-d ≤ 3*e) : False := by
  obtain ⟨a,b,r⟩ := p.regular.next p.toPeak v w
  have z := p.data
  rcases le_total d (1/4) with l₀|l₀
  · have q₀ := p.cut.trans (min_eq_left (by linarith only [l₀]))
    rw [q₀] at z r
    exact zone02 z r (p.medium (by linarith only [l₀]) p.range_s.1) p.drange.1 l₀
  have q₀ := p.cut.trans (min_eq_right (by linarith only [l₀]))
  rw [q₀] at z r
  rcases le_total d (1/3) with l₁|l₁
  · exact zone12 z r (p.medium l₁ p.range_s.1) l₀ l₁
  have y := (p.extra l₁).next p.toPeak v w
  rw [q₀] at y
  exact zone22 z r y l₁ p.drange.2.2.2

lemma Failure.last (v : 3*e ≤ s-d) : False := by
  obtain ⟨a,r⟩ := p.regular.last p.toPeak v
  have z := p.data
  rcases le_total d (1/4) with l₀|l₀
  · have q₀ := p.cut.trans (min_eq_left (by linarith only [l₀]))
    rw [q₀] at z r
    exact zone03 z r (p.medium (by linarith only [l₀]) p.range_s.1) p.drange.1 l₀
  have q₀ := p.cut.trans (min_eq_right (by linarith only [l₀]))
  rw [q₀] at z r
  rcases le_total d (1/3) with l₁|l₁
  · exact zone13 z r (p.medium l₁ p.range_s.1) l₀ l₁
  have y := (p.extra l₁).last p.toPeak v
  rcases le_total s (3/4) with h|h
  · exact zone23 z r y (sub_nonneg.mpr h) l₁ p.drange.2.2.2
  exact zone24 z r y (sub_nonneg.mpr h) l₁ p.drange.2.2.2

theorem Failure.impossible : False := by
  rcases le_total (s-d) (2*e) with w|w
  · exact p.first (by linarith only [p.range_s.1,p.cut.le.trans (min_le_right ..)]) w
  rcases le_total (s-d) (3*e) with z|z
  · exact p.next w z
  exact p.last z

omit p in
theorem estimate (v : Geometry V j g h d e s T) (y : Raw V j g q L B μ h d x m l) :
    x*(1-h) ≤ dot V g q := by
  by_contra! w
  exact Failure.impossible ⟨v,y,w⟩


end Frankl.QuarterFC
