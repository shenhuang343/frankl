module

public import Frankl.FifthBands

/-!
# The ten ratio intervals for the weighted estimate
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Tile (x y c D E F : ℝ) : Prop where
  checks : Tests y c D E F
  charge : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → x*b ≤ a → a ≤ y*b →
    fee a b ≤ b*(lg (a+b)+c)

lemma tile0 : Tile 0 2 (937/1000) (3/100) (18/1000) (17/2500) where
  checks := by constructor <;> norm_num
  charge := by
    intro a b h p l u
    exact fee_bound (j:=0/1) (k:=55/94) h p (by norm_num) (by norm_num) l u
      (by norm_num [lg])
      (power_upper 3 2 55 94 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)

lemma tile1 : Tile 2 (13/4) (690/1000) (3/100) (18/1000) (17/2500) where
  checks := by constructor <;> norm_num
  charge := by
    intro a b h p l u
    exact fee_bound (j:=84/53) (k:=12/31) h p (by norm_num) (by norm_num) l u
      (power_lower 3 1 84 53 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 17 13 12 31 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)

lemma tile2 : Tile (13/4) (19/5) (608/1000) (3/100) (18/1000) (17/2500) where
  checks := by constructor <;> norm_num
  charge := by
    intro a b h p l u
    exact fee_bound (j:=215/103) (k:=29/86) h p (by norm_num) (by norm_num) l u
      (power_lower 17 4 215 103 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 24 19 29 86 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)

lemma tile3 : Tile (19/5) 4 (578/1000) (37/1250) (18/1000) (17/2500) where
  checks := by constructor <;> norm_num
  charge := by
    intro a b h p l u
    exact fee_bound (j:=396/175) (k:=19/59) h p (by norm_num) (by norm_num) l u
      (power_lower 24 5 396 175 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 5 4 19 59 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)

lemma tile4 : Tile 4 (41/10) (570/1000) (147/5000) (18/1000) (17/2500) where
  checks := by constructor <;> norm_num
  charge := by
    intro a b h p l u
    exact fee_bound (j:=202/87) (k:=23/73) h p (by norm_num) (by norm_num) l u
      (power_lower 5 1 202 87 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 51 41 23 73 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)

lemma tile5 : Tile (41/10) (17/4) (567/1000) (283/10000) (18/1000) (17/2500) where
  checks := by constructor <;> norm_num
  charge := by
    intro a b h p l u
    exact fee_bound (j:=275/117) (k:=25/82) h p (by norm_num) (by norm_num) l u
      (power_lower 51 10 275 117 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 21 17 25 82 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)

lemma tile6 : Tile (17/4) (22/5) (563/1000) (537/20000) (18/1000) (17/2500) where
  checks := by constructor <;> norm_num
  charge := by
    intro a b h p l u
    exact fee_bound (j:=122/51) (k:=34/115) h p (by norm_num) (by norm_num) l u
      (power_lower 21 4 122 51 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 27 22 34 115 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)

lemma tile7 : Tile (22/5) (9/2) (557/1000) (537/20000) (18/1000) (17/2500) where
  checks := by constructor <;> norm_num
  charge := by
    intro a b h p l u
    exact fee_bound (j:=163/67) (k:=42/145) h p (by norm_num) (by norm_num) l u
      (power_lower 27 5 163 67 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 11 9 42 145 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)

lemma tile8 : Tile (9/2) 5 (561/1000) (609/25000) (163/10000) (17/2500) where
  checks := by constructor <;> norm_num
  charge := by
    intro a b h p l u
    exact fee_bound (j:=332/135) (k:=5/19) h p (by norm_num) (by norm_num) l u
      (power_lower 11 2 332 135 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 6 5 5 19 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)

lemma tile9 : Tile 5 6 (552/1000) (413/20000) (1209/100000) (29/5000) where
  checks := by constructor <;> norm_num
  charge := by
    intro a b h p l u
    exact fee_bound (j:=137/53) (k:=67/301) h p (by norm_num) (by norm_num) l u
      (power_lower 6 1 137 53 (by norm_num) (by decide) (by decide) (by decide +kernel))
      (power_upper 7 6 67 301 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by norm_num)

variable {n : ℕ} {a b w h l r q : ℝ}

set_option maxHeartbeats 800000 in
theorem fifth_grid (s : Speed l r q) (v : 0 ≤ h) (t : 3*h ≤ 2^n)
    (p : 0 < b) (e : 0 ≤ a) (cross : a*h ≤ b*2^n)
    (bound : a ≤ 6*b) (low : l*(a+b) ≤ 2^n) (high : 2^n ≤ 64*(a+b))
    (caps : NewCaps (2^n) h b (2*w-(n:ℝ)*b))
    (one : 3/2*b-(2*w-(n:ℝ)*b) ≤ 3/100*2^n)
    (two : b-(2*w-(n:ℝ)*b) ≤ 18/1000*2^n) :
    fee a b+r*b ≤ 2*(w+b) := by
  have gate {x : ℝ} (u : x*b ≤ a) : x*h ≤ 2^n := by
    apply le_of_mul_le_mul_right _ p
    linarith only [cross,mul_le_mul_of_nonneg_right u v]
  have co := caps.j00_00 (by linarith only [t])
  have l0 : 0*b ≤ a := by simpa using e
  rcases le_or_gt a (2*b) with u0|l1
  · exact fifth_band s tile0.checks e p u0 (tile0.charge e p l0 u0) low high
      one two co
  rcases le_or_gt a ((13/4)*b) with u1|l2
  · exact fifth_band s tile1.checks e p u1 (tile1.charge e p l1.le u1) low high
      one two co
  rcases le_or_gt a ((19/5)*b) with u2|l3
  · exact fifth_band s tile2.checks e p u2 (tile2.charge e p l2.le u2) low high
      one two co
  rcases le_or_gt a (4*b) with u3|l4
  · exact fifth_band s tile3.checks e p u3 (tile3.charge e p l3.le u3) low high
      (caps.j06_00 (by linarith only [gate l3.le,v])) two co
  rcases le_or_gt a ((41/10)*b) with u4|l5
  · exact fifth_band s tile4.checks e p u4 (tile4.charge e p l4.le u4) low high
      (caps.j06_01 (by linarith only [gate l4.le,v])) two co
  rcases le_or_gt a ((17/4)*b) with u5|l6
  · exact fifth_band s tile5.checks e p u5 (tile5.charge e p l5.le u5) low high
      (caps.j06_02 (by linarith only [gate l5.le,v])) two co
  rcases le_or_gt a ((22/5)*b) with u6|l7
  · exact fifth_band s tile6.checks e p u6 (tile6.charge e p l6.le u6) low high
      (caps.j06_03 (by linarith only [gate l6.le,v])) two co
  rcases le_or_gt a ((9/2)*b) with u7|l8
  · exact fifth_band s tile7.checks e p u7 (tile7.charge e p l7.le u7) low high
      (caps.j06_03 (by linarith only [gate l7.le,v])) two co
  rcases le_or_gt a (5*b) with u8|l9
  · exact fifth_band s tile8.checks e p u8 (tile8.charge e p l8.le u8) low high
      (caps.j06_04 (by linarith only [gate l8.le,v])) (caps.j04_00 (by linarith only [gate l8.le,v])) co
  exact fifth_band s tile9.checks e p bound (tile9.charge e p l9.le bound) low high
      (caps.j06_05 (by linarith only [gate l9.le,v])) (caps.j04_01 (by linarith only [gate l9.le,v])) (caps.j00_01 (by linarith only [gate l9.le,v]))



theorem Speed.boost (s : Speed l r q) (f : SignedGap.Inputs α) : Boost α (2*l) r (1/5) := by
  intro V A B a z j t d size
  rw [show (1:ℝ)-1/5=4/5 by norm_num]
  change fee #A #B + r*#B ≤ _
  by_cases empty : #B = 0
  · simp [fee,J,AverageGap.mass,card_eq_zero.mp empty]
  have g := Nat.pos_of_ne_zero empty
  have b : 0 < (#B:ℝ) := by exact_mod_cast g
  rcases le_total (6*(#B:ℝ)) #A with m|m
  · have u := s.base f a z j t d size
    rw [zero_mul,sub_zero] at u
    have v := six_gain b m
    unfold J at v
    linarith only [u,v,mul_le_mul_of_nonneg_right s.bounds.2.2 b.le]
  rcases le_total (64*((#A:ℝ)+#B)) (2^#V) with k|k
  · linarith only [remote a z j d g t k,mul_le_mul_of_nonneg_right s.bounds.2.1 b.le]
  exact fifth_grid (h:=#(cone V B)) s (by positivity) (by exact_mod_cast t) b
    (by positivity) (by exact_mod_cast UnionImage.stable j a z) m (by linarith only [size]) k
    (f.bounds V A B a z j t d) (f.earlier.plain V A B a z j t d).base
    (f.earlier.extra V A B a z j t d).q1


end Frankl.WeightedGap
