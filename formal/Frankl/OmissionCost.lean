module

public import Frankl.ShadowEntry

/-!
# Dimension-free supporting lines for the cost of generator classes
-/

@[expose] public section
namespace Frankl.MinimumShadow
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma positive_cost (A : CubeFamily α) : 0 ≤ cost A :=
  sum_nonneg fun _ _ => by unfold omissions;positivity

lemma line (n j d : ℕ) (s : j ≤ 2^n) (p : 0 < j) :
    omissions j ≤ (d:ℝ)-1 + j/2^d := by
  have u := omitted_line (n+d) j n
    (s.trans (Nat.pow_le_pow_right (by decide) (by omega))) p
  rw [pow_add,mul_comm (j:ℝ),
    mul_div_mul_left _ _ (by positivity : (2:ℝ)^n ≠ 0)] at u
  push_cast at u
  linarith only [u]

theorem cost_linear (p : B ⊆ V.powerset) (c : Joined B) (d : ℕ) :
    cost (dual V B) ≤ (d-1:ℝ)*#B + #(cone V B)/2^d := by
  have s (X : Finset α) (x : X ∈ dual V B) :
      #(gens (dual V B) X) ≤ 2^#V := by
    rw [← card_powerset]
    exact card_le_card fun _ h => mem_powerset.mpr
      ((mem_gens.mp h).1.trans (mem_powerset.mp (dual_cube V B x)))
  have u := sum_le_sum (s:=dual V B) fun X x => line #V _ d (s X x) (gen_pos _ _)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,dual_size p,mul_comm (#B:ℝ),
    ← sum_div,← Nat.cast_sum,volume,ClassAverage.opposite p c] at u
  exact u

theorem cost_log {q : ℕ} (p : P ⊆ V.powerset) (c : Joined P) (qp : 0 < q)
    (limit : q * #(cone V P) ≤ #P * 2^#V) :
    cost (dual V P) ≤ (#P:ℝ)*(#V-lg q) := by
  have e : (q:ℝ) * (∑ X ∈ dual V P, (#(gens (dual V P) X):ℝ)) ≤ #P*2^#V := by
    rw [← Nat.cast_sum,volume,ClassAverage.opposite p c]
    exact_mod_cast limit
  have g := sum_le_sum (s:=dual V P) (fun X _ =>
    ClassAverage.tangent _ #V q (gen_pos (dual V P) X) qp)
  simp only [sum_sub_distrib,sum_add_distrib, ← sum_mul, ← sum_div, ← mul_sum,
    sum_const, nsmul_eq_mul, dual_size p,mul_one] at g
  have t := (div_le_iff₀ (by positivity : (0:ℝ) < 2^#V)).mpr e
  unfold cost lg
  have := ln
  field_simp
  linarith only [g,t]

lemma lower_two (p : B ⊆ V.powerset) (c : Joined B) (s : 3*#(cone V B) ≤ 2^#V) :
    2*(#B:ℝ) - cost (dual V B) ≤ surplus V B := by
  have u := aggregate p c (small_levels s)
  push_cast at u
  unfold cost surplus
  linarith only [u]

lemma lower_three (p : B ⊆ V.powerset) (c : Joined B) (s : 6*#(cone V B) ≤ 2^#V) :
    3*(#B:ℝ) - cost (dual V B) ≤ surplus V B := by
  have g : Expansion #V #(cone V B) 3 := by
    intro k y
    have t := sixth (show 6*k ≤ 2^#V by omega)
    unfold phi at t
    omega
  have u := aggregate p c g
  push_cast at u
  unfold cost surplus
  linarith only [u]



lemma fifth (n j : ℕ) (g : 5*j ≤ 2^n) :
    5*j + 4*Frankl.F j ≤ 2*(n*j) := by
  rcases le_total (6*j) (2^n) with h|h
  · have t := sixth h
    unfold phi at t
    omega
  have u := plateau h (by omega)
  unfold phi at u
  rw [show (2:ℤ)^n = (↑(2^n:ℕ):ℤ) by norm_cast] at u
  omega

lemma fifth_levels (c : Closed A) (s : 5*#(domain A) ≤ 2^#V) :
    ∑ Y ∈ V.powerset, Classes.w A Y * (5/2 + 2*(#Y:ℝ) - #V) ≤ 0 := by
  have z := integrate_levels V.powerset (Classes.w A) (fun Y => 5/2 + 2*(#Y:ℝ) - #V)
    (fun Y _ => Classes.nonneg A Y) (fun Y _ => bounded A Y)
    (by norm_num) (by norm_num : (0:ℝ) ≤ 0)
  rw [mul_zero] at z
  apply z
  intro t v _
  obtain ⟨h,a⟩ := upper_level (V:=V) c v
  let H := V.powerset.filter fun X => t ≤ Classes.w A X
  have y : #H ≤ #(domain A) := card_le_card a
  have e : 5*(#H:ℝ) + 4*(∑ X ∈ H, (#X:ℝ)) ≤ 2*(#V*(#H:ℝ)) := by
    exact_mod_cast (show 5*#H + 4*(∑ X ∈ H, #X) ≤ 2*(#V*#H) from
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h.total_size) _).trans
       (fifth _ _ (by omega)))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  unfold H at e
  linarith only [e]

lemma by_fifths (x : X ∈ A) (n : ℕ) :
    5/2+2*(#X:ℝ)-n-omissions #(gens A X) ≤
      ∑ Y ∈ gens A X, Classes.w A Y*(5/2 + 2*(#Y:ℝ) - n) := by
  have h := individual x 0 n
  push_cast at h
  have u : ∑ Y ∈ gens A X, Classes.w A Y*(5/2 + 2*(#Y:ℝ) - n) =
      5/2 + ∑ Y ∈ gens A X, Classes.w A Y*(0+2*(#Y:ℝ)-n) := by
    conv_rhs => lhs; rw [← one_mul (5/2:ℝ),← Classes.mass x]
    rw [sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [u]
  linarith only [h]

theorem lower_fifth (p : P ⊆ V.powerset) (c : Joined P) (s : 5*#(cone V P) ≤ 2^#V) :
    5/2*(#P:ℝ) - cost (dual V P) ≤ surplus V P := by
  rw [← ClassAverage.opposite p c] at s
  have z := fifth_levels (dual_closed V c) s
  rw [Classes.by_class (dual_cube V P) _ (fun y t =>
    by rw [Classes.absent t,zero_mul])] at z
  have u := (sum_le_sum (s:=dual V P) fun _ x => by_fifths x #V).trans z
  rw [sum_sub_distrib,dual,sum_image (dual_inj p)] at u
  have e : ∑ X ∈ P, (5/2 + 2*(#(V \ X):ℝ) - #V) =
      (#P:ℝ)*(#V+5/2) - 2*mass P := by
    unfold mass
    rw [← nsmul_eq_mul,← sum_const,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro X x
    have v : (#(V \ X):ℝ) + #X = #V := by
      exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp (p x))
    linarith only [v]
  rw [e] at u
  unfold cost surplus dual
  linarith only [u]


end Frankl.MinimumShadow
