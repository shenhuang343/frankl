module

public import Frankl.RemoteBoost

/-!
# Five intervals of reciprocal density for each ratio of face sizes
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n : ℕ} {a b x y w k j c D E F l L t z r h u v : ℝ}

inductive Speed : ℝ → ℝ → ℝ → Prop where
  | s0 : Speed 7 (117/25) (4927/1250)
  | s1 : Speed 8 (118/25) 4
  | s2 : Speed 10 (477/100) 4
  | s3 : Speed 12 (481/100) 4

lemma Speed.bounds (s : Speed l r h) : 7 ≤ l ∧ r ≤ 481/100 ∧ r ≤ h+82/100 := by
  cases s <;> norm_num

lemma Speed.base (s : Speed l r h) (f : SignedGap.Inputs α) : Rate α (2*l) h 0 := by
  intro V A B a p j v c w
  cases s with
  | s0 =>
    exact AdjacentGap.increment f .p10 a p j v c
      (by linarith only [w,show 0 ≤ (#A:ℝ) by positivity,show 0 ≤ (#B:ℝ) by positivity])
  | _ =>
    exact f.rates.far a p j v c
      (by linarith only [w,show 0 ≤ (#A:ℝ) by positivity,show 0 ≤ (#B:ℝ) by positivity])

lemma fee_bound (e : 0 ≤ a) (p : 0 < b) (left : 0 < 1+x) (right : 0 < y)
    (low : x*b ≤ a) (high : a ≤ y*b) (lg₁ : j ≤ lg (1+x)) (lg₂ : lg (1+1/y) ≤ k)
    (test : 4/5*y*k-1/5*j ≤ c) :
    fee a b ≤ b*(lg (a+b)+c) := by
  have d := lower_log p left (show (1+x)*b ≤ a+b by linarith only [low]) lg₁
  have g := ratio_bound e p right high lg₂
  unfold fee J
  linarith only [g,mul_le_mul_of_nonneg_left d p.le,mul_le_mul_of_nonneg_left test p.le]

lemma fifth_added (e : 0 ≤ a) (p : 0 < b)
    (bound : a ≤ y*b) (cost : fee a b ≤ b*(lg (a+b)+c))
    (score : z*b-(2*w-(n:ℝ)*b) ≤ D*2^n) (d0 : 0 ≤ D)
    (left : 0 < l) (between : l < t) (low : l*(a+b) ≤ 2^n) (high : 2^n ≤ t*(a+b))
    (lg₁ : u ≤ lg l) (lg₂ : v ≤ lg t)
    (first : D*(y+1)*l ≤ u+(2+z-r-c)) (last : D*(y+1)*t ≤ v+(2+z-r-c)) :
    fee a b+r*b ≤ 2*(w+b) := by
  have pos : 0 < a+b := by positivity
  have s := line_secant pos left between low high lg₁ lg₂ first last
  have g : D*2^n ≤ b*((n:ℝ)-lg (a+b)+(2+z-r-c)) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [mul_le_mul_of_nonneg_right s p.le,
      mul_le_mul_of_nonneg_right (show a+b ≤ (y+1)*b by linarith only [bound])
        (by positivity : 0 ≤ D*2^n)]
  linarith only [score,g,cost]

structure Tests (y c D E F : ℝ) : Prop where
  d : 0 ≤ D
  e : 0 ≤ E
  f : 0 ≤ F
  t7 : D*(y+1)*7 ≤ 233/83+(2+3/2-117/25-c)
  t8 : D*(y+1)*8 ≤ 3+(2+3/2-118/25-c)
  t10 : D*(y+1)*10 ≤ 289/87+(2+3/2-118/25-c)
  u10 : E*(y+1)*10 ≤ 289/87+(2+1-477/100-c)
  u12 : E*(y+1)*12 ≤ 190/53+(2+1-481/100-c)
  u18 : E*(y+1)*18 ≤ 221/53+(2+1-481/100-c)
  v18 : F*(y+1)*18 ≤ 221/53+(2+0-481/100-c)
  v64 : F*(y+1)*64 ≤ 6+(2+0-481/100-c)



set_option maxHeartbeats 500000 in
theorem fifth_band (s : Speed l r h) (ck : Tests y c D E F)
    (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ y*b) (cost : fee a b ≤ b*(lg (a+b)+c))
    (low : l*(a+b) ≤ 2^n) (high : 2^n ≤ 64*(a+b))
    (one : 3/2*b-(2*w-(n:ℝ)*b) ≤ D*2^n)
    (two : b-(2*w-(n:ℝ)*b) ≤ E*2^n)
    (nil : 0*b-(2*w-(n:ℝ)*b) ≤ F*2^n) :
    fee a b+r*b ≤ 2*(w+b) := by
  have l7 : 233/83 ≤ lg 7 :=
    power_lower 7 1 233 83 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have l8 : 3 ≤ lg 8 := by have t := log_dyadic 3;norm_num at t;exact t.ge
  have l10 : 289/87 ≤ lg 10 :=
    power_lower 10 1 289 87 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have l12 : 190/53 ≤ lg 12 :=
    power_lower 12 1 190 53 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have l18 : 221/53 ≤ lg 18 :=
    power_lower 18 1 221 53 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have l64 : 6 ≤ lg 64 := by have t := log_dyadic 6;norm_num at t;exact t.ge
  have u : 0 < a+b := by positivity
  have q := s.bounds.2.1
  have mid : 1*b-(2*w-(n:ℝ)*b) ≤ E*2^n := by rwa [one_mul]
  rcases le_or_gt (8*(a+b)) (2^n) with t|t
  swap
  · have h1 : 7*(a+b) ≤ 2^n := (mul_le_mul_of_nonneg_right s.bounds.1 u.le).trans low
    have h2 : r ≤ 117/25 := by cases s <;> linarith only [u,t,low]
    exact fifth_added e p bound cost one ck.d (by norm_num) (by norm_num) h1 t.le l7 l8
      (by linarith only [h2,ck.t7]) (by linarith only [h2,ck.t8])
  rcases le_or_gt (10*(a+b)) (2^n) with v|v
  swap
  · have h2 : r ≤ 118/25 := by cases s <;> linarith only [u,v,low]
    exact fifth_added e p bound cost one ck.d (by norm_num) (by norm_num) t v.le l8 l10
      (by linarith only [h2,ck.t8]) (by linarith only [h2,ck.t10])
  rcases le_or_gt (12*(a+b)) (2^n) with k|k
  swap
  · have h2 : r ≤ 477/100 := by cases s <;> linarith only [u,k,low]
    exact fifth_added e p bound cost mid ck.e (by norm_num) (by norm_num) v k.le l10 l12
      (by linarith only [h2,ck.u10]) (by linarith only [h2,ck.u12])
  rcases le_or_gt (18*(a+b)) (2^n) with m|m
  swap
  · exact fifth_added e p bound cost mid ck.e (by norm_num) (by norm_num) k m.le l12 l18
      (by linarith only [q,ck.u12]) (by linarith only [q,ck.u18])
  exact fifth_added e p bound cost nil ck.f (by norm_num) (by norm_num) m high l18 l64
    (by linarith only [q,ck.v18]) (by linarith only [q,ck.v64])


end Frankl.WeightedGap
