module

public import Frankl.MiddleWidth

/-!
# The sparse increment at every reciprocal density of at least sixteen
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b q N T h o : ℝ}

lemma long_charge (e : 0 ≤ a) (p : 0 < b) (s : a ≤ q) (v : 3*b ≤ q) :
    (a+b)*lg (a+b)-a*lg a ≤
      b*(2/5*lg q+3/5*lg (a+b)+3/2) := by
  have u : 0 < q := by linarith
  have d : 0 ≤ lg (q+b)-lg q := sub_nonneg.mpr
    (div_le_div_of_nonneg_right (log_le_log u (by linarith)) ln.le)
  have x := shift e p s
  have y := shift_ratio e p s u
  have z := scale_charge p v
  have t : q+2*b/5 ≤ 30/29*(q+8*b/21) := by linarith
  linarith only [x,y,z,mul_le_mul_of_nonneg_right t d]

lemma long_width (n : ℕ) (m : ℝ) (p : 0 < m) (s : 32*m ≤ 2^n) :
    lg m+5 ≤ n := by
  have h := log_dyadic 5
  norm_num at h
  have u : lg 32 ≤ lg (2^n/m) :=
    div_le_div_of_nonneg_right (log_le_log (by norm_num) ((le_div_iff₀ p).mpr s)) ln.le
  rw [log_width _ p] at u
  linarith only [h,u]

lemma sixty_rate (f : Facts N h b o T) (large : N ≤ 6*h) : -(2/5)*o ≤ T := by
  have g := (f.rates large).1
  apply le_of_mul_le_mul_left _ (show 0 < N-h by linarith only [f.pos,f.small])
  linarith only [g,mul_le_mul_of_nonneg_right large f.o0]

lemma compare_sizes {k : ℕ} (p : B ⊆ V.powerset) (a : A ⊆ V.powerset) (j : Stable A B)
    (large : 2^#V ≤ k*#(cone V B)) : (#A:ℝ) ≤ k*(#B:ℝ) := by
  have s := UnionImage.stable j a p
  have z := (Nat.mul_le_mul_left #A large).trans
    (le_trans (le_of_eq (show #A*(k*#(cone V B))=k*(#A*#(cone V B)) by ring))
      (Nat.mul_le_mul_left k s))
  rw [← mul_assoc] at z
  exact_mod_cast Nat.le_of_mul_le_mul_right z (by positivity)

theorem increment (a : A ⊆ V.powerset) (p : B ⊆ V.powerset) (j : Stable A B)
    (small : 3*#(cone V B) ≤ 2^#V) (d : Controls V A B)
    (size : 8*((#A:ℝ)+#B) ≤ 2^#V) :
    ((#A:ℝ)+#B)*lg (#A+#B)-#A*lg #A+16/5*#B ≤ 2*(AverageGap.mass B+#B) := by
  by_cases z : #B = 0
  · rw [card_eq_zero.mp z]
    simp [AverageGap.mass]
  have pos : 0 < #B := Nat.pos_of_ne_zero z
  have pb : 0 < (#B:ℝ) := by exact_mod_cast pos
  have f := budget p j d small
  obtain ⟨q,r,s,t⟩ := upper_cost p a j pos 3 (by decide) small
  norm_num at s
  rcases le_total (6*#(cone V B)) (2^#V) with h|h
  · have c := ConeGap.charge (by positivity) pb r s
    have u := f.six (by exact_mod_cast h)
    unfold surplus at u
    linarith only [t,c,u,pb,mul_le_mul_of_nonneg_right precise.1 pb.le]
  rcases le_total (32*((#A:ℝ)+#B)) (2^#V) with v|v
  · have c := long_charge (by positivity) pb r s
    have u := sixty_rate f (by exact_mod_cast h)
    unfold surplus at u
    have e := long_width _ _ (by positivity) v
    linarith only [t,c,u,mul_le_mul_of_nonneg_left e pb.le,pb]
  rcases le_total (2^#V) (5*#(cone V B)) with y|y
  · have k := compare_sizes p a j y
    norm_num at k
    exact middle_five pb (by positivity) size v k (targets p j d small).zero
  have k := compare_sizes p a j h
  norm_num at k
  exact middle_six pb (by positivity) size v k (middle_shadow p j d h y)


end Frankl.LevelGap
