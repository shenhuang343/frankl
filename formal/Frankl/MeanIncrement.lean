module

public import Frankl.MeanSlope

/-!
# Sparse increments with a separate allowance after six rows
-/

@[expose] public section
namespace Frankl.SharpMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b q h w y r N : ℝ} {n : ℕ}

lemma shifted_six (e : 0 ≤ a) (p : 0 < b) (s : a ≤ q) (v : 6*b ≤ q) :
    (a+b)*lg (a+b)-a*lg a ≤ b*lg q+7*b*(51/229) := by
  have t : 0 < q := by linarith
  have z := chord_bound (x:=q) (y:=q*(7/6)) t.le (by positivity)
    (s:=q-6*b) (t:=6*b) (by linarith) (by linarith) (by linarith)
    (m:=q+b) (by ring)
  rw [log_prod t (by norm_num)] at z
  apply (shift e p s).trans
  apply le_of_mul_le_mul_left _ t
  linarith only [z,mul_le_mul_of_nonneg_left log_six
    (by positivity : 0 ≤ 7*b*q)]

lemma ratio_from_count (n0 : 0 < N) (e : 0 ≤ a) (cross : a*h ≤ b*N) (q0 : 0 ≤ q) (s : N ≤ q*h) :
    a ≤ q*b := by
  apply le_of_mul_le_mul_right _ n0
  linarith only [mul_le_mul_of_nonneg_left s e,mul_le_mul_of_nonneg_left cross q0]

lemma four_cases (e : 0 ≤ a) (p : 0 < b)
    (low : 27/8*(a+b) ≤ 2^n) (high : 2^n ≤ 16*(a+b)) (large : 2^n ≤ 6*h)
    (cross : a*h ≤ b*2^n) (f : Charges (2^n) h b (2*w-(n:ℝ)*b)) :
    (a+b)*lg (a+b)-a*lg a+171/50*b ≤ 2*(w+b) := by
  have hl (c : ℝ) := ratio_from_count (q:=c) (by positivity : (0:ℝ) < 2^n) e cross
  rcases le_total (5*h) (2^n) with k|k
  · exact six_interval e p (hl _ (by norm_num) large) low high (f.one large k)
  rcases le_total (9*h) (2*2^n) with m|m
  · exact five_interval e p (hl _ (by norm_num) k) low high (f.two k m)
  rcases le_total (17*h) (4*2^n) with v|v
  · exact nine_interval e p (hl _ (by norm_num) (by linarith only [m])) low high (f.three m v)
  exact seventeen_interval e p (hl _ (by norm_num) (by linarith only [v])) low high f.base

lemma finite_interval (e : 0 ≤ a) (p : 0 < b)
    (low : 27/8*(a+b) ≤ 2^n) (high : 2^n ≤ 32*(a+b)) (large : 2^n ≤ 6*h)
    (cross : a*h ≤ b*2^n) (f : Charges (2^n) h b (2*w-(n:ℝ)*b))
    (z : -(2*w-(n:ℝ)*b) ≤ 1/100*2^n)
    (pick : r = 171/50 ∨ r = 343/100 ∧ a ≤ 3*b) :
    (a+b)*lg (a+b)-a*lg a+r*b ≤ 2*(w+b) := by
  rcases pick with rfl|⟨rfl,c⟩
  · rcases le_total (2^n) (16*(a+b)) with u|u
    · exact four_cases e p low u large cross f
    exact zero_interval e p
      (ratio_from_count (by positivity) e cross (by norm_num) large) u high z
  rcases le_total (2^n) (16*(a+b)) with u|u
  · exact exceptional_interval e p c low u f.base
  exact zero_exceptional e p c u high z


theorem upper_increment (rule : FaceRule α) (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (j : Stable A B) (small : 3*#(cone V B) ≤ 2^#V) (d : Controls V A B)
    (step : 27/8*((#A:ℝ)+#B) ≤ 2^#V)
    (pick : r = 171/50 ∨ r = 343/100 ∧ (#A:ℝ) ≤ 3*#B) :
    ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+r*#B ≤ 2*(AverageGap.mass B+#B) := by
  by_cases z : #B = 0
  · rw [card_eq_zero.mp z]
    simp [AverageGap.mass]
  have pos : 0 < #B := Nat.pos_of_ne_zero z
  have pb : 0 < (#B:ℝ) := by exact_mod_cast pos
  have price : r ≤ 343/100 := by rcases pick with h|⟨h,_⟩ <;> norm_num [h]
  have cut := mul_le_mul_of_nonneg_right price pb.le
  have f := budget p j d small
  rcases le_total (6*#(cone V B)) (2^#V) with h|h
  · obtain ⟨q,k,s,t⟩ := upper_cost p a j pos 6 (by decide) h
    norm_num at s
    have c := shifted_six (by positivity) pb k s
    have u := f.six (by exact_mod_cast h)
    unfold MinimumShadow.surplus at u
    linarith only [t,c,u,pb,cut]
  rcases le_total (32*((#A:ℝ)+#B)) (2^#V) with v|v
  · obtain ⟨q,k,s,t⟩ := upper_cost p a j pos 3 (by decide) small
    norm_num at s
    have c := long_charge (by positivity) pb k s
    have u := sixty_rate f (by exact_mod_cast h)
    unfold MinimumShadow.surplus at u
    have e := long_width _ _ (by positivity) v
    linarith only [t,c,u,mul_le_mul_of_nonneg_left e pb.le,pb,cut]
  exact finite_interval (by positivity) pb step v (h:=#(cone V B)) (by exact_mod_cast h)
    (by exact_mod_cast UnionImage.stable j a p) (rule V A B a p j small d)
    (targets p j d small).zero pick

lemma cost_after_six (z : 3 ≤ b) :
    6*171/50+171/50*b ≤ 6*(5-lg 3)+343/100*b := by
  linarith only [z,log_three]

lemma short_lower (small : a ≤ 4) (large : 9 ≤ a+b)
    (lo : a*lg a+4*(a-1) ≤ 2*y) (hi : b*(lg b/2+1+lg 3/2) ≤ w) :
    (a+b)*lg (a+b)+171/50*(a+b) ≤ 2*(y+w+b) := by
  have p : 0 < a+b := by linarith
  have t := mul_le_mul_of_nonneg_left (unit (b/(a+b))) p.le
  rw [scaled_h p] at t
  linarith only [small,large,t,lo,hi,
    mul_le_mul_of_nonneg_right precise.1 (show 0 ≤ b by linarith)]

end Frankl.SharpMean
