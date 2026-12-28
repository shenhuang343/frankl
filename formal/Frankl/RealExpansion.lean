module

public import Frankl.CutDense

/-!
# Expansion rates with real coefficients and the five twenty-sixths cutoff
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

def Expands (n h : ℕ) (β : ℝ) :=
  ∀ j ≤ h, β*j + 2*Frankl.F j ≤ (n:ℝ)*j

lemma levels_real {β : ℝ} (c : Closed A) (s : Expands #V #(domain A) β) :
    ∑ Y ∈ V.powerset, w A Y * (β + 2*(#Y:ℝ) - #V) ≤ 0 := by
  have z := integrate_levels V.powerset (w A) (fun Y => β + 2*(#Y:ℝ) - #V)
    (fun Y _ => Classes.nonneg A Y) (fun Y _ => bounded A Y)
    (by norm_num) (by norm_num : (0:ℝ) ≤ 0)
  rw [mul_zero] at z
  apply z
  intro t v _
  obtain ⟨h,a⟩ := upper_level (V:=V) c v
  let H := V.powerset.filter fun X => t ≤ w A X
  have y : #H ≤ #(domain A) := card_le_card a
  have e : (∑ X ∈ H, (#X:ℝ)) ≤ Frankl.F #H := by exact_mod_cast h.total_size
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  have g := s _ y
  unfold H at g e
  linarith only [e,g]

lemma per_class (β : ℝ) (x : X ∈ A) (n : ℕ) :
    β+2*(#X:ℝ)-n-omissions #(gens A X) ≤
      ∑ Y ∈ gens A X, Classes.w A Y*(β + 2*(#Y:ℝ) - n) := by
  have h := individual x 0 n
  push_cast at h
  have u : ∑ Y ∈ gens A X, Classes.w A Y*(β + 2*(#Y:ℝ) - n) =
      β + ∑ Y ∈ gens A X, Classes.w A Y*(0+2*(#Y:ℝ)-n) := by
    conv_rhs => lhs; rw [← one_mul (β:ℝ),← Classes.mass x]
    rw [sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [u]
  linarith only [h]

theorem real_bound {β : ℝ} (p : P ⊆ V.powerset) (c : Joined P) (s : Expands #V #(cone V P) β) :
    β*(#P:ℝ) - MinimumShadow.cost (dual V P) ≤ surplus V P := by
  rw [← ClassAverage.opposite p c] at s
  have z := levels_real (dual_closed V c) s
  rw [Classes.by_class (dual_cube V P) _ (fun y t =>
    by rw [Classes.absent t,zero_mul])] at z
  have u := (sum_le_sum (s:=dual V P) fun _ x => per_class β x #V).trans z
  rw [sum_sub_distrib,dual,sum_image (dual_inj p)] at u
  have e : ∑ X ∈ P, (β + 2*(#(V \ X):ℝ) - #V) =
      (#P:ℝ)*(#V+β) - 2*AverageGap.mass P := by
    unfold AverageGap.mass
    rw [← nsmul_eq_mul,← sum_const,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro X x
    have v : (#(V \ X):ℝ) + #X = #V := by
      exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp (p x))
    linarith only [v]
  rw [e] at u
  unfold MinimumShadow.cost surplus dual
  linarith only [u]

lemma cutoff (n j : ℕ) (g : 26*j ≤ 5*2^n) :
    13*j+10*Frankl.F j ≤ 5*(n*j) := by
  rcases le_total (6*j) (2^n) with h|h
  · have t := sixth h
    unfold phi at t
    omega
  have u := plateau h (by omega)
  unfold phi at u
  rw [show (2:ℤ)^n = (↑(2^n:ℕ):ℤ) by norm_cast] at u
  omega

lemma lower_cutoff (p : P ⊆ V.powerset) (c : Joined P) (s : 26*#(cone V P) ≤ 5*2^#V) :
    13/5*(#P:ℝ)-MinimumShadow.cost (dual V P) ≤ surplus V P := by
  apply real_bound p c
  intro j h
  have u : 13*(j:ℝ)+10*Frankl.F j ≤ 5*(#V*(j:ℝ)) := by
    exact_mod_cast cutoff #V j (by omega)
  linarith only [u]

end Frankl.Truncation
