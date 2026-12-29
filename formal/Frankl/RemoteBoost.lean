module

public import Frankl.EntropyFifth

/-!
# The weighted increment outside the finite density range
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b N h q : ℝ}

lemma tiny_shadow (a : A ⊆ V.powerset) (p : B ⊆ V.powerset) (j : Stable A B)
    (pos : 0 < #B) (s : 11*#(cone V B) ≤ 2^#V) :
    fee #A #B + 481/100*#B ≤ 2*(AverageGap.mass B+#B) := by
  obtain ⟨q,u,v,k⟩ := upper_cost p a j pos 6 (by decide) (by omega)
  norm_num at v
  have b : 0 < (#B:ℝ) := by exact_mod_cast pos
  have g := lower_eleventh p j.1 s
  unfold MinimumShadow.surplus at g
  linarith only [k,b,g,six_fee (by positivity) b u v]

lemma middle_cut (e : 0 ≤ a) (p : 0 < b) (l : 0 ≤ h) (s : 6*h ≤ N)
    (c : a*h ≤ b*N) (w : 32*(a+b) ≤ N) (far : 6*b ≤ a ∨ 64*(a+b) ≤ N) :
    ∃ q : ℝ, 0 < q ∧ 32*q ≤ N ∧ q*h ≤ b*N ∧ fee a b ≤ b*(lg q+79/100) := by
  rcases le_total (6*b) a with t|t
  · exact ⟨a,by linarith,by linarith,c,six_fee e p le_rfl t⟩
  rcases far with u|u
  · exact ⟨a,by linarith,by linarith,c,six_fee e p le_rfl u⟩
  rcases le_total (2*b) a with v|v
  · exact ⟨6*b,by positivity,by linarith only [u,v],
      by linarith only [mul_le_mul_of_nonneg_left s p.le],six_fee e p t le_rfl⟩
  refine ⟨2*(a+b),by positivity,by linarith only [u],?_,tiny_fee e p v⟩
  linarith only [mul_le_mul_of_nonneg_left s p.le,mul_le_mul_of_nonneg_right v l]

lemma mid_shadow (a : A ⊆ V.powerset) (p : B ⊆ V.powerset) (j : Stable A B)
    (d : Controls V A B) (pos : 0 < #B) (s : 6*#(cone V B) ≤ 2^#V)
    (l : 2^#V ≤ 11*#(cone V B)) (w : 32*((#A:ℝ)+#B) ≤ 2^#V)
    (far : 6*(#B:ℝ) ≤ #A ∨ 64*((#A:ℝ)+#B) ≤ 2^#V) :
    fee #A #B + 481/100*#B ≤ 2*(AverageGap.mass B+#B) := by
  have b : 0 < (#B:ℝ) := by exact_mod_cast pos
  obtain ⟨q,z,u,k,t⟩ := middle_cut (a:=#A) (h:=#(cone V B)) (N:=2^#V)
    (by positivity) b (by positivity) (by exact_mod_cast s)
    (by exact_mod_cast UnionImage.stable j a p) w far
  have y := mid_size p j d b s l z u k
  unfold MinimumShadow.surplus at y
  linarith only [t,y]

lemma broad_shadow (a : A ⊆ V.powerset) (p : B ⊆ V.powerset) (j : Stable A B)
    (d : Controls V A B) (pos : 0 < #B) (s : 3*#(cone V B) ≤ 2^#V)
    (l : 2^#V ≤ 6*#(cone V B)) (w : 64*((#A:ℝ)+#B) ≤ 2^#V) :
    fee #A #B + 481/100*#B ≤ 2*(AverageGap.mass B+#B) := by
  have b : 0 < (#B:ℝ) := by exact_mod_cast pos
  obtain ⟨q,k,v,t⟩ := upper_cost p a j pos 3 (by decide) s
  norm_num at v
  have c := fifth_charge (by positivity) b k v
  have u := sixty_rate (budget p j d s) (by exact_mod_cast l)
  unfold MinimumShadow.surplus at u
  have f : lg (2^6) ≤ lg (2^#V/((#A:ℝ)+#B)) :=
    div_le_div_of_nonneg_right (log_le_log (by positivity)
      ((le_div_iff₀ (by positivity)).mpr (by norm_num;exact w))) ln.le
  rw [log_dyadic,log_width _ (by positivity)] at f
  push_cast at f
  linarith only [t,c,u,mul_le_mul_of_nonneg_left f b.le,b]



lemma six_gain (p : 0 < b) (h : 6*b ≤ a) :
    fee a b + 82/100*b ≤ J (a+b)-J a := by
  have v := ConeGap.shift (by positivity) p h
  rw [show 6*b+b=7*b by ring,log_prod (by norm_num) p,log_prod (by norm_num) p] at v
  have x : 87/31 ≤ lg 7 :=
    power_lower 7 1 87 31 (by norm_num) (by decide) (by decide) (by decide +kernel)
  have y : lg 6 ≤ 106/41 :=
    power_upper 6 1 106 41 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel)
  unfold fee J
  linarith only [p,v,mul_le_mul_of_nonneg_left x p.le,mul_le_mul_of_nonneg_left y p.le]

theorem remote (a : A ⊆ V.powerset) (p : B ⊆ V.powerset) (j : Stable A B)
    (d : Controls V A B) (pos : 0 < #B) (s : 3*#(cone V B) ≤ 2^#V)
    (w : 64*((#A:ℝ)+#B) ≤ 2^#V) :
    fee #A #B + 481/100*#B ≤ 2*(AverageGap.mass B+#B) := by
  rcases le_total (11*#(cone V B)) (2^#V) with y|y
  · exact tiny_shadow a p j pos y
  rcases le_total (6*#(cone V B)) (2^#V) with t|t
  · exact mid_shadow a p j d pos t y
      (by linarith only [w,show 0 ≤ (#A:ℝ) by positivity,show 0 ≤ (#B:ℝ) by positivity]) (.inr w)
  exact broad_shadow a p j d pos s t w


end Frankl.WeightedGap
