module

public import Frankl.PairSlope

/-!
# Affine bounds for two neighbouring face counts
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b d D u v x y z k L R t : ℝ}

lemma diagonal_secant (l : 0 < a) (r : 0 < b) (e : a ≤ 1) (f : b ≤ 1)
    (s : 0 ≤ x) (q : 0 ≤ y) (w : 0 < x+y) (c : x*a+y*b = (x+y)*t) :
    x*diagonal a+y*diagonal b ≤ (x+y)*diagonal t := by
  have i := secant w l r (le_refl _) (le_refl _) s q rfl c
  rw [mul_div_cancel_left₀ _ w.ne'] at i
  have j := chord_bound l.le r.le s q w c
  have h := chord_bound (sub_nonneg.mpr e) (sub_nonneg.mpr f) s q w
    (m:=1-t) (by linarith only [c])
  unfold diagonal
  linarith only [c,i,j,h]

def Line (d D u v L : ℝ) : Prop :=
  0 < d ∧ d < D ∧ ∃ a b k R, Slope a b L k R ∧
    u+v*d = a ∧ u+v*D = b ∧
    let m := (d+D)/2
    m*lg m+ell*(d-m) ≤ m*diagonal a ∧
    m*lg m+ell*(D-m) ≤ m*diagonal b

lemma Line.algebra (e : Line d D u v L) (lo : d ≤ z) (hi : z ≤ D)
    (p : 0 < x) (s : x ≤ y) (q : y ≤ 1) (h : expression x y < lg z) :
    x+L*(y-x) < u+v*z := by
  obtain ⟨j,k,a,b,G,R,E,w,r,c,f⟩ := e
  have vp : 0 ≤ v := by
    have m : 0 ≤ v*(D-d) := by linarith only [w,r,E.wide]
    exact nonneg_of_mul_nonneg_left m (sub_pos.mpr k)
  have a₁ : a ≤ u+v*z := by linarith only [w,mul_le_mul_of_nonneg_left lo vp]
  have a₂ : u+v*z ≤ b := by linarith only [r,mul_le_mul_of_nonneg_left hi vp]
  apply E.line a₁ a₂ p s q
  have m : 0 < (d+D)/2 := by linarith only [j,k]
  have l := sub_nonneg.mpr lo
  have b₀ := sub_nonneg.mpr hi
  have t : 0 < D-z+(z-d) := by linarith only [k]
  have o := diagonal_secant E.left (E.left.trans_le E.wide) (E.wide.trans E.short.le)
    E.short.le b₀ l t (t:=u+v*z) (by rw [← w,← r];ring)
  have g := tangent m (j.trans_le lo)
  have i : lg z ≤ diagonal (u+v*z) := by
    apply le_of_mul_le_mul_left _ (mul_pos m t)
    linarith only [mul_le_mul_of_nonneg_left c b₀,mul_le_mul_of_nonneg_left f l,
      mul_le_mul_of_nonneg_left o m.le,mul_le_mul_of_nonneg_left g t.le]
  exact h.trans_le i

theorem Line.counts (e : Line d D u v L) (rule : QuarterMean.Rule α) (c : Joined P)
    (r : Strict P) (w : A = P ∩ V.powerset) (f : H = P ∩ (insert i V).powerset)
    (b : A.Nonempty) (n : 10 ≤ #H) (lo : d*(#P:ℝ) ≤ 2^#V) (hi : 2^#V ≤ D*(#P:ℝ)) :
    (#A:ℝ)+L*(#H-#A) < u*#P+v*2^#V := by
  have m : A ⊆ H := by
    rw [w,f]
    intro X x
    exact mem_inter.mpr ⟨(mem_inter.mp x).1,
      mem_powerset.mpr ((mem_powerset.mp (mem_inter.mp x).2).trans (subset_insert ..))⟩
  have k : 0 < (#A:ℝ) := by exact_mod_cast card_pos.mpr b
  have p : (#A:ℝ) ≤ #H := by exact_mod_cast card_le_card m
  have g : (#H:ℝ) ≤ #P := by exact_mod_cast card_le_card (show H ⊆ P from f ▸ inter_subset_left)
  have j := (k.trans_le p).trans_le g
  have l := e.algebra ((le_div_iff₀ j).mpr lo) ((div_le_iff₀ j).mpr hi)
    (div_pos k j) (div_le_div_of_nonneg_right p j.le) ((div_le_one j).mpr g)
    (paired rule c r w f b n)
  field_simp at l
  linarith only [l]

lemma diagonal_value {p q : ℝ} (_l : 0 < t) (r : t < 1)
    (w : lg (1/t) ≤ p) (d : q ≤ lg (1/(1-t))) :
    7/2*t-(2-t)*p+(1-t)*q ≤ diagonal t := by
  have neg (z : ℝ) : lg (1/z) = -lg z := by rw [lg,one_div,log_inv,neg_div];rfl
  rw [neg] at w d
  unfold diagonal
  linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ 2-t by linarith only [r]),
    mul_le_mul_of_nonneg_left d (sub_nonneg.mpr r.le)]



lemma line_test {p A₁ B₁ : ℝ} (dp : 0 < d) (width : d < D)
    (s : Slope a b L k R) (w : u+v*d = a) (r : u+v*D = b)
    (log : lg ((d+D)/2) ≤ p)
    (low : A₁ ≤ diagonal a) (high : B₁ ≤ diagonal b)
    (e : (d+D)/2*p+144269/100000*(d-(d+D)/2) ≤ (d+D)/2*A₁)
    (f : (d+D)/2*p+14427/10000*(D-(d+D)/2) ≤ (d+D)/2*B₁) :
    Line d D u v L := by
  refine ⟨dp,width,a,b,k,R,s,w,r,?_⟩
  have m : 0 ≤ (d+D)/2 := by linarith only [dp,width]
  have k := mul_le_mul_of_nonneg_left log m
  constructor
  · linarith only [k,e,mul_le_mul_of_nonneg_left low m,
      mul_le_mul_of_nonpos_right ell_range.1 (show d-(d+D)/2 ≤ 0 by linarith only [width])]
  linarith only [k,f,mul_le_mul_of_nonneg_left high m,
    mul_le_mul_of_nonneg_right ell_range.2 (show 0 ≤ D-(d+D)/2 by linarith only [width])]


end Frankl.AdjacentGap
