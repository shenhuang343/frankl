module

public import Frankl.QuarterSmall

/-!
# Checking the endpoints for upper shadows above one sixth
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {n : ℕ} {a b w h r : ℝ}

lemma log_two_pow : 2 ≤ lg 4 := by
  have z := log_dyadic 2
  norm_num at z
  exact z.ge

lemma log_forty : 53/10 ≤ lg 40 := by
  have z := log_le_log (by positivity) (by norm_num : (2:ℝ)^53 ≤ 40^10)
  rw [log_pow,log_pow] at z
  push_cast at z
  exact (le_div_iff₀ ln).mpr (by linarith only [z])
lemma six_band (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 6*b)
    (s : 4*(a+b) ≤ 2^n) (v : 2^n ≤ 16*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 21/1000*2^n) :
    (a+b)*lg (a+b)-a*lg a+3531/1000*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_six) score
    (by norm_num) (by norm_num) s v log_two_pow log_four.ge (by norm_num) (by norm_num)

lemma five_band (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 5*b)
    (s : 4*(a+b) ≤ 2^n) (v : 2^n ≤ 16*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 51/2000*2^n) :
    (a+b)*lg (a+b)-a*lg a+3531/1000*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_six_fifths) score
    (by norm_num) (by norm_num) s v log_two_pow log_four.ge (by norm_num) (by norm_num)

lemma nine_band (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 9/2*b)
    (s : 4*(a+b) ≤ 2^n) (v : 2^n ≤ 16*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 57/2000*2^n) :
    (a+b)*lg (a+b)-a*lg a+3531/1000*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_nine) score
    (by norm_num) (by norm_num) s v log_two_pow log_four.ge (by norm_num) (by norm_num)

lemma seventeen_band (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 17/4*b)
    (s : 4*(a+b) ≤ 2^n) (v : 2^n ≤ 16*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 3/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+3531/1000*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_seventeen) score
    (by norm_num) (by norm_num) s v log_two_pow log_four.ge (by norm_num) (by norm_num)

lemma exceptional_band (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 3*b)
    (s : 4*(a+b) ≤ 2^n) (v : 2^n ≤ 16*(a+b))
    (score : 3/2*b-(2*w-(n:ℝ)*b) ≤ 3/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+73/20*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_third_cost) score
    (by norm_num) (by norm_num) s v log_two_pow log_four.ge (by norm_num) (by norm_num)

lemma zero_six (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 6*b)
    (s : 16*(a+b) ≤ 2^n) (v : 2^n ≤ 40*(a+b))
    (score : -(2*w-(n:ℝ)*b) ≤ 1/125*2^n) :
    (a+b)*lg (a+b)-a*lg a+3531/1000*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_six)
    (z:=0) (d:=1/125) (by simpa using score)
    (by norm_num) (by norm_num) s v log_four.ge log_forty (by norm_num) (by norm_num)

lemma zero_five (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 5*b)
    (s : 16*(a+b) ≤ 2^n) (v : 2^n ≤ 40*(a+b))
    (score : -(2*w-(n:ℝ)*b) ≤ 1/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+3531/1000*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_six_fifths)
    (z:=0) (d:=1/100) (by simpa using score)
    (by norm_num) (by norm_num) s v log_four.ge log_forty (by norm_num) (by norm_num)

lemma zero_three (e : 0 ≤ a) (p : 0 < b) (bound : a ≤ 3*b)
    (s : 16*(a+b) ≤ 2^n) (v : 2^n ≤ 40*(a+b))
    (score : -(2*w-(n:ℝ)*b) ≤ 1/100*2^n) :
    (a+b)*lg (a+b)-a*lg a+73/20*b ≤ 2*(w+b) :=
  added e p (by norm_num) (by norm_num) bound (by norm_num;exact log_third_cost)
    (z:=0) (d:=1/100) (by simpa using score)
    (by norm_num) (by norm_num) s v log_four.ge log_forty (by norm_num) (by norm_num)


lemma peak (e : 0 ≤ a) (p : 0 < b)
    (low : 4*(a+b) ≤ 2^n) (high : 2^n ≤ 16*(a+b)) (large : 2^n ≤ 6*h)
    (cross : a*h ≤ b*2^n) (f : Charges (2^n) h b (2*w-(n:ℝ)*b)) :
    (a+b)*lg (a+b)-a*lg a+3531/1000*b ≤ 2*(w+b) := by
  have hl (c : ℝ) := ratio_from_count (q:=c) (by positivity : (0:ℝ) < 2^n) e cross
  rcases le_total (5*h) (2^n) with k|k
  · exact six_band e p (hl _ (by norm_num) large) low high (f.one large k)
  rcases le_total (9*h) (2*2^n) with m|m
  · exact five_band e p (hl _ (by norm_num) k) low high (f.two k m)
  rcases le_total (17*h) (4*2^n) with v|v
  · exact nine_band e p (hl _ (by norm_num) (by linarith only [m])) low high (f.three m v)
  exact seventeen_band e p (hl _ (by norm_num) (by linarith only [v])) low high f.base

lemma width_forty (p : 0 < a) (s : 40*a ≤ 2^n) : lg a+53/10 ≤ n := by
  have u : lg 40 ≤ lg (2^n/a) :=
    div_le_div_of_nonneg_right (log_le_log (by norm_num) ((le_div_iff₀ p).mpr s)) ln.le
  rw [log_width _ p] at u
  linarith only [log_forty,u]

theorem extra_rows (rule : FaceRule α) (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (j : Stable A B) (small : 3*#(cone V B) ≤ 2^#V) (d : Controls V A B)
    (width : 4*((#A:ℝ)+#B) ≤ 2^#V) (pick : Allow #A #B r) :
    ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+r*#B ≤ 2*(AverageGap.mass B+#B) := by
  by_cases z : #B = 0
  · rw [card_eq_zero.mp z]
    simp [AverageGap.mass]
  have pos : 0 < #B := Nat.pos_of_ne_zero z
  have pb : 0 < (#B:ℝ) := by exact_mod_cast pos
  rcases le_total (6*#(cone V B)) (2^#V) with h|h
  · exact small_shadow a p j d pos h width pick
  rcases le_total (40*((#A:ℝ)+#B)) (2^#V) with v|v
  · obtain ⟨q,k,s,t⟩ := upper_cost p a j pos 3 (by decide) small
    norm_num at s
    have c := long_charge (by positivity) pb k s
    have u := sixty_rate (budget p j d small) (by exact_mod_cast h)
    unfold MinimumShadow.surplus at u
    have e := width_forty (by positivity) v
    linarith only [t,c,u,mul_le_mul_of_nonneg_left e pb.le,pb,
      mul_le_mul_of_nonneg_right (allow_le pick) pb.le]
  have g := rule V A B a p j small d
  have y := (targets p j d small).zero
  rcases pick with rfl|⟨rfl,k⟩
  · rcases le_total (2^#V) (16*((#A:ℝ)+#B)) with x|x
    · exact peak (by positivity) pb width x (h:=#(cone V B)) (by exact_mod_cast h)
        (by exact_mod_cast UnionImage.stable j a p) g
    rcases le_total (5*#(cone V B)) (2^#V) with l|l
    · have q := compare_sizes p a j h
      norm_num at q
      exact zero_six (by positivity) pb q x v (middle_shadow p j d h l)
    have q := compare_sizes p a j l
    norm_num at q
    exact zero_five (by positivity) pb q x v y
  rcases le_total (2^#V) (16*((#A:ℝ)+#B)) with x|x
  · exact exceptional_band (by positivity) pb k width x g.base
  exact zero_three (by positivity) pb k x v y

end Frankl.QuarterMean
