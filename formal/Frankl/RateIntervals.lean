module

public import Frankl.OutsideRate

/-!
# Three intervals for the reciprocal density
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

inductive Scale : ℝ → ℝ → ℝ → ℝ → Prop where
  | r0 : Scale 6 (387/100) 0 (928/359)
  | r1 : Scale 8 4 0 3
  | r2 : Scale 4 (387/100) (37/500) 2
  | r3 : Scale (41/10) (387/100) (63/1000) (686/337)
  | r4 : Scale (171/40) (387/100) (13/250) (874/417)
  | r5 : Scale (9/2) (387/100) (21/500) (447/206)
  | r6 : Scale (47/10) 4 (23/250) (547/245)
  | r7 : Scale 5 4 (19/250) (339/146)
  | r8 : Scale (21/4) 4 (61/1000) (311/130)
  | r9 : Scale (11/2) 4 (47/1000) (1333/542)
  | r10 : Scale (111/20) 4 (39/1000) (539/218)
  | r11 : Scale (29/5) 4 (7/200) (563/222)

lemma Scale.log {l r z i : ℝ} (s : Scale l r z i) : i ≤ lg l := by
  cases s with
  | r0 => exact (power_lower 6 1 928 359 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r1 => simpa using (power_lower (x:=8) 8 1 3 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r2 => simpa using (power_lower (x:=4) 4 1 2 1 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r3 => exact (power_lower 41 10 686 337 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r4 => exact (power_lower 171 40 874 417 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r5 => exact (power_lower 9 2 447 206 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r6 => exact (power_lower 47 10 547 245 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r7 => exact (power_lower 5 1 339 146 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r8 => exact (power_lower 21 4 311 130 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r9 => exact (power_lower 11 2 1333 542 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r10 => exact (power_lower 111 20 539 218 (by norm_num) (by decide) (by decide) (by decide +kernel))
  | r11 => exact (power_lower 29 5 563 222 (by norm_num) (by decide) (by decide) (by decide +kernel))

lemma Scale.valid {l r z i : ℝ} (s : Scale l r z i) :
    0 < l ∧ l < 11 ∧ r ≤ 4 ∧ 0 ≤ z := by
  cases s <;> norm_num

lemma at11 : 1875/542 ≤ lg 11 :=
  (power_lower 11 1 1875 542 (by norm_num) (by decide) (by decide) (by decide +kernel))

lemma at21 : 571/130 ≤ lg 21 :=
  (power_lower 21 1 571 130 (by norm_num) (by decide) (by decide) (by decide +kernel))


structure Cell (x y t k j D E F : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 < y
  high : 21 < t
  dpos : 0 ≤ D
  epos : 0 ≤ E
  fpos : 0 ≤ F
  fee : lg (1+1/y) ≤ k
  height : j ≤ lg t
  first : ∀ {l r z i : ℝ}, Scale l r z i → D*(y+1)*l ≤ i+(2+3/2-(r-z*x)-y*k)
  second : D*(y+1)*11 ≤ 1875/542+(2+3/2-4-y*k)
  third : E*(y+1)*11 ≤ 1875/542+(2+1-4-y*k)
  fourth : E*(y+1)*21 ≤ 571/130+(2+1-4-y*k)
  fifth : F*(y+1)*21 ≤ 571/130+(2+0-4-y*k)
  sixth : F*(y+1)*t ≤ j+(2+0-4-y*k)

variable {l r z a b w x y t i k j D E F : ℝ} {n : ℕ}

theorem Cell.increment (c : Cell x y t k j D E F) (s : Scale l r z i)
    (e : 0 ≤ a) (p : 0 < b) (low : l*(a+b) ≤ 2^n) (high : 2^n ≤ t*(a+b))
    (a₁ : x*b ≤ a) (a₂ : a ≤ y*b)
    (d : 3/2*b-(2*w-(n:ℝ)*b) ≤ D*2^n)
    (g : b-(2*w-(n:ℝ)*b) ≤ E*2^n)
    (f : 0*b-(2*w-(n:ℝ)*b) ≤ F*2^n) :
    (a+b)*lg (a+b)-a*lg a+r*b-z*a ≤ 2*(w+b) := by
  obtain ⟨u,v,q,h⟩ := s.valid
  rcases le_total (2^n) (11*(a+b)) with y₁|y₁
  · have last : D*(y+1)*11 ≤ 1875/542+(2+3/2-(r-z*x)-y*k) := by
      linarith only [q,mul_nonneg h c.left,c.second]
    have a := added e p c.right c.dpos a₂ c.fee d u v low y₁ s.log at11 (c.first s) last
    linarith only [a,mul_le_mul_of_nonneg_left a₁ h]
  have v₁ : r*b-z*a ≤ 4*b := by
    linarith only [mul_le_mul_of_nonneg_right q p.le,mul_nonneg h e]
  rcases le_total (2^n) (21*(a+b)) with y₂|y₂
  · have u := added e p c.right c.epos a₂ c.fee (z:=1) (w:=w) (n:=n) (by simpa using g)
      (by norm_num) (by norm_num) y₁ y₂ at11 at21 c.third c.fourth
    linarith only [u,v₁]
  have u := added e p c.right c.fpos a₂ c.fee f (by norm_num) c.high
    y₂ high at21 c.height c.fifth c.sixth
  linarith only [u,v₁]


end Frankl.SignedGap
