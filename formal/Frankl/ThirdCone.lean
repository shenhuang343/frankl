module

public import Frankl.RankTransfer

/-!
# The two binary supporting lines at cone density one third
-/

@[expose] public section
namespace Frankl.ConeGap
open Finset LocalWeights AverageGap Real CommonBinary UnionImage EdgeStability StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {b k v : ℕ}

lemma low_profile (lo : 2^k ≤ b) (mid : 3*b ≤ 4*2^k) :
    2*Frankl.F b ≤ k*b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [F_pow_add k t (by omega),Nat.mul_add k]
  have := full_cube k
  have a := third (show 3*t ≤ 2^k by omega)
  unfold phi at a
  omega

lemma high_profile (mid : 4*2^k ≤ 3*b) (hi : b ≤ 2*2^k) :
    2*Frankl.F b + 4*2^k ≤ k*b + 3*b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 2^k ≤ b by omega)
  rw [F_pow_add k t (by omega),Nat.mul_add k]
  have := full_cube k
  have a := minimum (show 3*(2^k-t) ≤ 2*2^k by omega)
  rw [reflection (by omega)] at a
  unfold phi at a
  omega

lemma pair_of_lines (p : 0 < b) (lo : 2^k ≤ b) (hi : b ≤ 2*2^k) :
    ∃ r, (b:ℝ)*lg b/2 + 5*b/3 + Frankl.F b ≤ b*line r (3*b) := by
  have x : 0 < (b:ℝ) := by exact_mod_cast p
  have t := power_chord (b:=b) (k:=k) (by exact_mod_cast lo) (by exact_mod_cast hi)
  have e (r : ℕ) : b * line r (3*b) = (b:ℝ)*(r+1) - 2^r/3 := by
    unfold line
    field_simp
  rcases le_total (3*b) (4*2^k) with a|a
  · have z : 2*(Frankl.F b:ℝ) ≤ k*b := by exact_mod_cast low_profile lo a
    refine ⟨k+2,?_⟩
    rw [e,pow_add]
    push_cast
    linarith only [z,t,show (2:ℝ)^k ≤ b by exact_mod_cast lo]
  have z : 2*(Frankl.F b:ℝ) + 4*2^k ≤ k*b+3*b := by exact_mod_cast high_profile a hi
  refine ⟨k+3,?_⟩
  rw [e,pow_add]
  push_cast
  linarith only [z,t,show (b:ℝ) ≤ 2*2^k by exact_mod_cast hi]



theorem thirds (p : P ⊆ V.powerset) (cl : Joined P) (pos : 0 < #P)
    (size : 3*#P ≤ v) (limit : v*#(cone V P) ≤ #P*2^#V) :
    (#P:ℝ)*lg #P/2+5*#P/3+#P*(lg v-lg (3*#P))/2 ≤ mass P := by
  let k := Nat.log 2 #P
  have lo : 2^k ≤ #P := Nat.pow_log_le_self _ pos.ne'
  have hi : #P ≤ 2*2^k := by
    have h : #P < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) #P
    rw [pow_succ] at h
    omega
  obtain ⟨r,t⟩ := pair_of_lines pos lo hi
  have u := transfer (by omega) size (real_rank p cl limit (by omega) pos) r
  push_cast at u
  have m : 0 < (#P:ℝ) := by exact_mod_cast pos
  have y := mul_le_mul_of_nonneg_left u m.le
  rw [mul_div_cancel₀ _ m.ne'] at y
  linarith only [y,t]

/-- Restricted Reimer bound for a family whose up-closure occupies at most one third. -/
theorem one_third (p : P ⊆ V.powerset) (cl : Joined P) (pos : 0 < #P)
    (small : 3*#(cone V P) ≤ 2^#V) :
    (#P:ℝ)*lg #P/2+5*#P/3 ≤ mass P := by
  have s : 3*#P*#(cone V P) ≤ #P*2^#V := by
    rw [mul_comm 3 #P,mul_assoc]
    exact Nat.mul_le_mul_left _ small
  have t := thirds p cl pos (le_refl _) s
  push_cast at t
  simpa using t

theorem increment (a : A ⊆ V.powerset) (p : P ⊆ V.powerset) (h : Stable A P)
    (pos : 0 < #P) (small : 3*#(cone V P) ≤ 2^#V) :
    (((#A:ℝ)+#P)*lg (#A+#P)-#A*lg #A)/2+delta*#P ≤ mass P+#P := by
  let v := max #A (3*#P)
  have h₁ : #A ≤ v := le_max_left ..
  have h₂ : 3*#P ≤ v := le_max_right ..
  have s : v*#(cone V P) ≤ #P*2^#V := by
    unfold v
    rcases le_total #A (3*#P) with x|x
    · rw [max_eq_right x,mul_comm 3 #P,mul_assoc]
      exact Nat.mul_le_mul_left _ small
    rw [max_eq_left x]
    exact UnionImage.stable h a p
  exact add_face (by positivity) (by exact_mod_cast pos) (by exact_mod_cast h₁)
    (by exact_mod_cast h₂) (thirds p h.1 pos h₂ s)


end Frankl.ConeGap
