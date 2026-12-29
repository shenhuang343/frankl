module

public import Frankl.SliceChange

/-!
# Rational planes from an upper chord and a lower tangent
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {x y z u v t N m L R a b p q s w e h j f g : ℝ}

lemma inv_lg (x : ℝ) : lg (1/x) = -lg x := by
  rw [lg,one_div,log_inv,neg_div]
  rfl

lemma between_lines (l : 0 ≤ a) (r : a < b) (lo : a ≤ x) (hi : x ≤ b)
    (u : a*(lg a+p) ≤ q) (v : b*(lg b+p) ≤ q) :
    x*(lg x+p) ≤ q := by
  have d := sub_nonneg.mpr lo
  have k := sub_nonneg.mpr hi
  have h := chord_bound l (l.trans r.le) k d (by linarith only [r]) (m:=x) (by ring)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr r)
  linarith only [h,mul_le_mul_of_nonneg_left u k,mul_le_mul_of_nonneg_left v d]

lemma ratio_log (l : 0 < L) (e : a ≤ lg (L/2)) (k : 2/L*(p-a) ≤ q) :
    2/L*(lg (2/L)+p) ≤ q := by
  have d : lg (2/L) = -lg (L/2) := by
    rw [← inv_lg]
    congr 1
    field_simp
  rw [d]
  linarith only [k,mul_le_mul_of_nonneg_left e (show 0 ≤ 2/L by positivity)]

lemma lower_plane (h : 0 ≤ x) (p : 0 < N) (w : 0 < e) (l : lg e ≤ a)
    (t : a-1/2-144269/100000 ≤ b) :
    -(b+1/2)*x-14427/10000/e*N ≤ x*lg (x/N) := by
  rcases h.eq_or_lt with d|d
  · rw [← d,mul_zero,zero_mul,zero_sub]
    exact neg_nonpos.mpr (by positivity)
  have f := tangent (div_pos d p) (one_div_pos.mpr w)
  rw [inv_lg] at f
  have c := mul_le_mul_of_nonneg_left f p.le
  rw [← mul_assoc N _ (lg _ - _),mul_div_cancel₀ _ p.ne',
    mul_left_comm N ell,mul_sub,mul_div_cancel₀ _ p.ne'] at c
  have y := mul_le_mul_of_nonneg_right ell_range.2 (div_nonneg p.le w.le)
  rw [mul_one_div] at c
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [c,y,mul_le_mul_of_nonneg_right ell_range.1 d.le,
    mul_le_mul_of_nonneg_right t d.le,mul_le_mul_of_nonneg_right l d.le]

def Plane (L R p q s : ℝ) : Prop :=
  ∀ {N x y u v : ℝ}, Change N x y u v → L*y ≤ 2*N → 2*N ≤ R*y →
    v-u ≤ p*x+q*y+s*N

theorem build_plane (l : 0 < L) (r : L < R) (k : 0 < e) (j : lg e ≤ a)
    (z : b ≤ lg (L/2)) (w : t ≤ lg (R/2))
    (cut : a-1/2-144269/100000 ≤ p)
    (first : 2/L*(1/2-q-b) ≤ s-3/100-14427/10000/e)
    (last : 2/R*(1/2-q-t) ≤ s-3/100-14427/10000/e) :
    Plane L R p q s := by
  intro N x y u v c d f
  have i := c.pos
  have h := l.trans r
  have hi : y/N ≤ 2/L := by
    rw [div_le_div_iff₀ i l]
    linarith only [d]
  have lo : 2/R ≤ y/N := by
    rw [div_le_div_iff₀ h i]
    linarith only [f]
  have p₀ : 2/R < 2/L := div_lt_div_of_pos_left (by norm_num) l r
  have gt := between_lines (by positivity) p₀ lo hi (ratio_log h w last) (ratio_log l z first)
  have g := mul_le_mul_of_nonneg_right gt i.le
  rw [mul_right_comm (y/N),div_mul_cancel₀ _ i.ne'] at g
  linarith only [c.curve,lower_plane c.small i k j cut,g]


end Frankl.AdjacentGap
