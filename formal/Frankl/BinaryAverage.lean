module

public import Frankl.BinaryGrowth

/-!
# A gap of 53/48 with an additive correction and an inclusive criterion
-/

@[expose] public section
namespace Frankl.BinaryGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {m w : ℕ}

lemma no_integer_tie (p : 0 < m) : m^(24*m) * 2^(53*m+60) ≠ 2^(48*w) := by
  intro e
  have d : m ∣ 2^(48*w) := by
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨k,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  have y : 2^(k*(24*m)+(53*m+60)) = 2^(48*w) := by
    rw [pow_add,pow_mul,← h]
    exact e
  have z := (Nat.pow_right_inj (by decide : 1 < 2)).mp y
  have l : k*(24*m) = 24*(k*m) := by ring
  have v : 3 ∣ m := by omega
  rw [h] at v
  exact (show ¬ (3:ℕ) ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow v)

lemma log_price (p : 0 < m) :
    log ((m:ℝ)^(24*m)*2^(53*m+60)) =
      48*((m:ℝ)*lg m/2+53*m/48+5/4)*log 2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  unfold lg
  have u := ln
  field_simp
  ring

lemma exact_test (p : 0 < m) :
    (m:ℝ)*lg m/2+53*m/48+5/4 ≤ w ↔ m^(24*m)*2^(53*m+60) < 2^(48*w) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [lt_iff_le_and_ne,and_iff_left (no_integer_tie p)]
  have c : m^(24*m)*2^(53*m+60) ≤ 2^(48*w) ↔
      (m:ℝ)^(24*m)*2^(53*m+60) ≤ 2^(48*w) := by norm_cast
  conv_rhs => rw [c,← log_le_log_iff (by positivity) (by positivity),log_price p,log_pow]
  push_cast
  rw [mul_le_mul_iff_left₀ ln]
  constructor <;> intro u <;> linarith only [u]

lemma strict_test (p : 0 < m) (s : m^(24*m)*2^(53*m+60) < 2^(48*w)) :
    (m:ℝ)*lg m/2+53*m/48+5/4 < w := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have u : (m:ℝ)^(24*m)*2^(53*m+60) < 2^(48*w) := by exact_mod_cast s
  have v := log_lt_log (by positivity) u
  rw [log_price p,log_pow] at v
  push_cast at v
  linarith only [lt_of_mul_lt_mul_right v ln.le]



theorem integer_test (cl : Joined P) (m : 3 ≤ #P) (r : Reduces P) :
    #P^(24*#P)*2^(53*#P+60) < 2^(48*(∑ X ∈ P, #X)) := by
  apply (exact_test (by omega)).mp
  rw [Nat.cast_sum]
  exact internal_gap cl m r

theorem strict_mean (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Strict P) :
    log #P/(2*log 2)+53/48+5/(4*#P) < (∑ X ∈ P, (#X:ℝ))/#P := by
  have n := five cl r z
  have g := integer_test cl (by omega) (fun _ => fails_stop cl r)
  have v := strict_test (by omega) g
  rw [Nat.cast_sum] at v
  have p : 0 < (#P:ℝ) := by exact_mod_cast (show 0 < #P by omega)
  apply (lt_div_iff₀ p).mpr
  rw [show log #P/(2*log 2) = lg #P/2 by unfold lg; ring,
    show 5/((4:ℝ)*#P) = 5/4/#P by ring,add_mul,div_mul_cancel₀ _ p.ne']
  linarith only [v]

/-- The low-average case with rational constants and an inclusive hypothesis. -/
theorem abundant (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#P ≤ log #P/(2*log 2)+53/48+5/(4*#P)) :
    ∃ i, #P ≤ 2 * degree P i := by
  by_contra! r
  exact (strict_mean cl z r).not_ge low

theorem integer (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(48*(∑ X ∈ P, #X)) ≤ #P^(24*#P)*2^(53*#P+60)) :
    ∃ i, #P ≤ 2 * degree P i := by
  by_contra! r
  have n := five cl r z
  exact (integer_test cl (by omega) (fun _ => fails_stop cl r)).not_ge low



/-- Integer linear tests. A single choice of scale suffices in either branch. -/
theorem linear (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (t : ℕ)
    (low : 48*(∑ X ∈ P, #X)+43*2^t < (24*t+96)*#P+60 ∨
        48*(∑ X ∈ P, #X)+54*2^t < (24*t+104)*#P+60) :
    ∃ i, #P ≤ 2 * degree P i := by
  by_contra! r
  have n := five cl r z
  obtain ⟨x,y⟩ := all_lines cl (by omega) (fun _ => fails_stop cl r) t
  unfold left right mass at *
  rcases low with v|v
  · have h : 48*(∑ X ∈ P, (#X:ℝ))+43*2^t < (24*t+96)*#P+60 :=
      by exact_mod_cast v
    linarith only [x,h]
  have h : 48*(∑ X ∈ P, (#X:ℝ))+54*2^t < (24*t+104)*#P+60 :=
    by exact_mod_cast v
  linarith only [y,h]

theorem augmented (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(48*(∑ X ∈ P, #X)) ≤ #(insert ∅ P)^(24*#(insert ∅ P))*2^(53*#(insert ∅ P)+60)) :
    ∃ i, #P ≤ 2 * degree P i := by
  obtain ⟨X,u,n⟩ := z
  have e : ∑ X ∈ insert ∅ P, #X = ∑ X ∈ P, #X := by
    by_cases g : ∅ ∈ P
    · rw [insert_eq_of_mem g]
    simp [sum_insert g]
  obtain ⟨i,d⟩ := integer (insert_empty cl) ⟨X,mem_insert_of_mem u,n⟩ (by rwa [e])
  rw [empty_degree] at d
  exact ⟨i,(card_le_card (subset_insert ..)).trans d⟩


end Frankl.BinaryGap
