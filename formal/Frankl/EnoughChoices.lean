module

public import Frankl.UniformMargins

/-!
# Bounding the number of faces with too few unblocked labels
-/

@[expose] public section
namespace Frankl.Restricted
open Finset LocalWeights StopEvents Classes SingleFace

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


omit [DecidableEq α] in
lemma exp_sum (W : Finset α) : ∑ Y ∈ W.powerset, (2:ℕ)^#Y = 3^#W := by
  have g := prod_one_add W (f:=fun _ => (2:ℕ))
  simp only [prod_const,show (1:ℕ)+2 = 3 from rfl] at g
  exact g.symm

lemma exp_bound (s : ℕ) (W : Finset α) :
    #(short s W) * 2^#W ≤ 2^s * 3^#W := by
  calc
    _ = ∑ _Y ∈ short s W, 2^#W := by simp
    _ ≤ ∑ Y ∈ short s W, 2^s * 2^#Y := by
      refine sum_le_sum fun Y y => ?_
      obtain ⟨u,g⟩ := mem_filter.mp y
      rw [card_sdiff_of_subset (mem_powerset.mp u)] at g
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ Y ∈ W.powerset, 2^s * 2^#Y :=
      sum_le_sum_of_subset_of_nonneg short_fit fun _ _ _ => Nat.zero_le _
    _ = _ := by rw [← mul_sum,exp_sum]

lemma exp_arithmetic (s : ℕ) :
    1024*(2^s * 3^(3*s+25)) ≤ 4^(3*s+25) := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    rw [show 3*(s+1)+25 = 3*s+25+3 by omega,pow_add (3:ℕ),pow_add (4:ℕ),pow_succ (2:ℕ) s]
    linarith only [ih, show (0:ℕ) ≤ 4^(3*s+25) from Nat.zero_le _]

theorem plentiful (s : ℕ) (m : #W = 3*s+25) :
    1023*#(short s W) ≤ #(enough s W) := by
  have e : 1024*(2^s * 3^#W) ≤ 4^#W := m.symm ▸ exp_arithmetic s
  have g : 1024 * #(short s W) * 2^#W ≤ 2^#W * 2^#W := by
    rw [mul_assoc,← mul_pow]
    exact (Nat.mul_le_mul_left _ (exp_bound s W)).trans e
  have k := Nat.le_of_mul_le_mul_right g (by positivity)
  have l := parts s W
  omega

theorem keep_sign {a b : ℤ} (pos : 0 ≤ a) (bnd : b ≤ 1023*a)
    {u v : ℕ} (uv : 1023*u ≤ v) : 0 ≤ (v:ℤ)*a - (u:ℤ)*b := by
  have h : (1023:ℤ)*u ≤ v := by exact_mod_cast uv
  linarith only [mul_le_mul_of_nonneg_right h pos,
    mul_le_mul_of_nonneg_left bnd (show (0:ℤ) ≤ u by positivity)]

end Frankl.Restricted
