module

public import Frankl.Rising
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring

/-!
# Average size in a family stable under unions
-/

@[expose] public section
namespace Frankl.UnionImage
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- The binary profile never exceeds half the bit entropy times the size.
This is an integer version, including zero. -/
theorem binary_profile (m : ℕ) : 2^(2*Frankl.F m) ≤ m^m := by
  by_cases t : m ≤ 1
  · rcases (show m = 0 ∨ m = 1 by omega) with e | e <;> simp [e]
  obtain ⟨k,eq|eq⟩ : ∃ k, m = 2*k ∨ m = 2*k+1 := ⟨m/2,by omega⟩
  · subst m
    have h := binary_profile k
    rw [F_even, show 2*(2*Frankl.F k+k) = 2*k+2*Frankl.F k+2*Frankl.F k by omega,
      pow_add,pow_add,mul_pow,show k^(2*k) = k^k*k^k by rw [← pow_add]; congr 1; omega,
      mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
  · subst m
    have h := binary_profile k
    have g := binary_profile (k+1)
    rw [F_odd,show 2*(Frankl.F k+Frankl.F (k+1)+k) =
      2*k+2*Frankl.F k+2*Frankl.F (k+1) by omega,pow_add,pow_add,mul_assoc]
    calc
      _ ≤ 2^(2*k)*(k^k*(k+1)^(k+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h g)
      _ = (4*k*(k+1))^k*(k+1) := by
        rw [pow_mul,show (2:ℕ)^2 = 4 by decide,pow_succ,mul_pow,mul_pow]
        ring
      _ ≤ ((2*k+1)^2)^k*(2*k+1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by nlinarith) k) (by omega)
      _ = _ := by rw [← pow_mul,pow_succ]
termination_by m
decreasing_by all_goals omega

open Real

theorem log_profile (m : ℕ) :
    2 * (Frankl.F m : ℝ) * log 2 ≤ m * log m := by
  have q : (2:ℝ)^(2*Frankl.F m) ≤ (m:ℝ)^m := by exact_mod_cast binary_profile m
  have h := log_le_log (by positivity) q
  rw [log_pow,log_pow] at h
  push_cast at h
  exact h

lemma log_row (a : Representation P V S f) (x : X ∈ P) {q : ℕ} (hq : 0 < q) :
    log q ≤ (#X + (#(V \ f X):ℝ))*log 2 +
      ((q:ℝ)*2^#(f X \ X)/2^#V-1) := by
  have v : #X + #(f X \ X) + #(V \ f X) = #V := by
    rw [Nat.add_comm #X,card_sdiff_add_card_eq_card (a.inc _ x),
      Nat.add_comm,card_sdiff_add_card_eq_card (a.under x)]
  have n : (#X:ℝ) + #(f X \ X) + #(V \ f X) = #V := by exact_mod_cast v
  have q' : 0 < (q:ℝ) := by positivity
  have t := log_le_sub_one_of_pos (by positivity :
    (0:ℝ) < q * (2:ℝ)^#(f X \ X) / 2^#V)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at t
  linarith [congrArg (· * log 2) n]


theorem refined (a : Q ⊆ V.powerset) (b : P ⊆ V.powerset) (h : Stable Q P)
    (z : Q.Nonempty) :
    (#P:ℝ) * log #Q ≤ ((∑ X ∈ P, (#X:ℝ)) + Frankl.F #P) * log 2 := by
  obtain ⟨f,v,g,j⟩ := combined a b h
  have p : (∑ X ∈ P, (#(V \ f X) : ℝ)) ≤ (Frankl.F #P:ℝ) := by exact_mod_cast g
  have e : (#Q:ℝ) * (∑ X ∈ P, (2:ℝ)^#(f X \ X)) ≤ (#P:ℝ) * 2^#V := by
    exact_mod_cast j
  have t := sum_le_sum (s:=P) (fun X x => log_row v x (card_pos.mpr z))
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,← sum_mul,
    ← sum_div,← mul_sum,mul_one] at t
  have r := (div_le_iff₀ (by positivity : (0:ℝ) < 2^#V)).mpr e
  linarith [mul_le_mul_of_nonneg_right p (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem average (a : Q ⊆ V.powerset) (b : P ⊆ V.powerset) (h : Stable Q P)
    (z : Q.Nonempty) (w : P.Nonempty) :
    log #Q / log 2 - log #P / (2*log 2) ≤ (∑ X ∈ P, (#X:ℝ)) / #P := by
  have t := refined a b h z
  have l : 0 < log 2 := log_pos (by norm_num)
  have g : 0 < (#P:ℝ) := by exact_mod_cast card_pos.mpr w
  apply (le_div_iff₀ g).mpr
  field_simp
  linarith [log_profile #P]

theorem reimer (b : P ⊆ V.powerset) (h : Joined P) (z : P.Nonempty) :
    log #P / (2*log 2) ≤ (∑ X ∈ P, (#X:ℝ)) / #P := by
  have x := average b b ⟨h,h⟩ z z
  rw [show log #P / log 2 - log #P / (2*log 2) = log #P / (2*log 2) by ring] at x
  exact x

end Frankl.UnionImage
