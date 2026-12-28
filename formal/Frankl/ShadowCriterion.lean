module

public import Frankl.SparseShadow

/-!
# A 7/5 gap for the mean size of nonempty members
-/

@[expose] public section
namespace Frankl.MinimumShadow
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability SixTail StoppedFibre WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

lemma downward (r : Reduces P) (u : A ⊆ P) : Reduces A := by
  intro V s h
  apply r V s
  intro i t
  have k : upper (A ∩ V.powerset) V i ⊆ upper (P ∩ V.powerset) V i := by
    intro X x
    obtain ⟨a,Y,y,b,c⟩ := mem_filter.mp x
    exact mem_filter.mpr ⟨a,Y,inter_subset_inter u Subset.rfl y,b,c⟩
  exact (h i t).trans (Nat.mul_le_mul_left _ (card_le_card k))

lemma without_empty (cl : Joined P) : Joined (P.erase ∅) := by
  intro X x Y y
  obtain ⟨n,a⟩ := mem_erase.mp x
  obtain ⟨_,b⟩ := mem_erase.mp y
  exact mem_erase.mpr ⟨fun e => n (subset_empty.mp
    ((subset_union_left : X ⊆ X ∪ Y).trans (le_of_eq e))),cl _ a _ b⟩

lemma positive_rows (z : ∃ X ∈ P, X.Nonempty) : 0 < #(P.erase ∅) := by
  obtain ⟨X,x,y⟩ := z
  exact card_pos.mpr ⟨X,mem_erase.mpr ⟨y.ne_empty,x⟩⟩

lemma erase_zero (P : CubeFamily α) : mass (P.erase ∅) = mass P := by
  by_cases h : ∅ ∈ P
  · unfold mass
    simpa only [card_empty,Nat.cast_zero,add_zero] using
      sum_erase_add P (fun X => (#X:ℝ)) h
  rw [erase_eq_of_notMem h]

theorem unrounded (cl : Joined P) (r : Reduces P) :
    (#(P.erase ∅):ℝ)*lg #(P.erase ∅)+14/5*#(P.erase ∅) ≤ 2*mass P := by
  rw [← erase_zero]
  exact MinimumShadow.total (without_empty cl) (downward r (erase_subset ..)) (notMem_erase _ _)

variable {m w : ℕ}

lemma no_integer_tie (p : 0 < m) : m^(5*m)*2^(14*m) ≠ 2^(10*w) := by
  intro e
  have d : m ∣ 2^(10*w) := by
    rw [← e]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨k,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  have y : 2^(k*(5*m)+14*m) = 2^(10*w) := by
    rw [pow_add,pow_mul,← h]
    exact e
  have z := (Nat.pow_right_inj (by decide : 1 < 2)).mp y
  have l : k*(5*m) = 5*(k*m) := by ring
  have v : 5 ∣ m := by omega
  rw [h] at v
  exact (show ¬ (5:ℕ) ∣ 2 by decide) ((by decide : Nat.Prime 5).dvd_of_dvd_pow v)

lemma log_price (p : 0 < m) :
    log ((m:ℝ)^(5*m)*2^(14*m)) = 5*((m:ℝ)*lg m+14/5*m)*log 2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  unfold lg
  have u := ln
  field_simp

lemma exact_test (p : 0 < m) : (m:ℝ)*lg m+14/5*m ≤ 2*w ↔
    m^(5*m)*2^(14*m) < 2^(10*w) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  rw [lt_iff_le_and_ne,and_iff_left (no_integer_tie p)]
  have c : m^(5*m)*2^(14*m) ≤ 2^(10*w) ↔
      (m:ℝ)^(5*m)*2^(14*m) ≤ 2^(10*w) := by norm_cast
  conv_rhs => rw [c,← log_le_log_iff (by positivity) (by positivity),log_price p,log_pow]
  push_cast
  rw [mul_le_mul_iff_left₀ ln]
  constructor <;> intro u <;> linarith only [u]

lemma strict_test (p : 0 < m) (s : m^(5*m)*2^(14*m) < 2^(10*w)) :
    (m:ℝ)*lg m+14/5*m < 2*w := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast p
  have u : (m:ℝ)^(5*m)*2^(14*m) < 2^(10*w) := by exact_mod_cast s
  have v := log_lt_log (by positivity) u
  rw [log_price p,log_pow] at v
  push_cast at v
  linarith only [lt_of_mul_lt_mul_right v ln.le]

theorem integer_gap (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Reduces P) :
    #(P.erase ∅)^(5*#(P.erase ∅))*2^(14*#(P.erase ∅)) < 2^(10*(∑ X ∈ P, #X)) := by
  apply (exact_test (positive_rows z)).mp
  rw [Nat.cast_sum]
  exact unrounded cl r

theorem strict_average (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty) (r : Reduces P) :
    log #(P.erase ∅)/(2*log 2)+7/5 < (∑ X ∈ P, (#X:ℝ))/#(P.erase ∅) := by
  have p := positive_rows z
  have h := strict_test p (integer_gap cl z r)
  rw [Nat.cast_sum] at h
  apply (lt_div_iff₀ (by exact_mod_cast p : 0 < (#(P.erase ∅):ℝ))).mpr
  rw [show log #(P.erase ∅)/(2*log 2) = lg #(P.erase ∅)/2 by unfold lg; ring]
  linarith only [h]

/-- The mean in the hypothesis counts only nonempty sets. The degree in the
conclusion and the half-frequency threshold refer to the original family. -/
theorem abundant (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : (∑ X ∈ P, (#X:ℝ))/#(P.erase ∅) ≤ log #(P.erase ∅)/(2*log 2)+7/5) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (strict_average cl z (fun _ => fails_stop cl r)).not_ge low

theorem abundant_integer (cl : Joined P) (z : ∃ X ∈ P, X.Nonempty)
    (low : 2^(10*(∑ X ∈ P, #X)) ≤ #(P.erase ∅)^(5*#(P.erase ∅))*2^(14*#(P.erase ∅))) :
    ∃ i, #P ≤ 2*degree P i := by
  by_contra! r
  exact (integer_gap cl z (fun _ => fails_stop cl r)).not_ge low

end Frankl.MinimumShadow
