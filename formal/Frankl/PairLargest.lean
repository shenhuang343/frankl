module

public import Frankl.PairLimitProduct

/-!
# Existence of the extremal count and its convergence after normalization
-/

@[expose] public section
namespace Frankl.PairLimits
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {n k b j r : ℕ} {s t u : ℝ}

open scoped Classical in
noncomputable def possible (n : ℕ) :=
  (range (2^n+1)).filter (Pure n)

lemma possible_iff : k ∈ possible n ↔ Pure n k := by
  classical
  rw [possible,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le h.bounded),h⟩⟩

lemma nonempty (n : ℕ) : (possible n).Nonempty := ⟨0,possible_iff.mpr (starting n)⟩

noncomputable def peak (n : ℕ) := (possible n).max' (nonempty n)

lemma extremal (n : ℕ) : Pure n (peak n) :=
  possible_iff.mp (max'_mem _ _)

lemma Pure.le_peak (h : Pure n k) : k ≤ peak n :=
  le_max' _ _ (possible_iff.mpr h)

theorem sharp (n : ℕ) : Count (n+2) (peak n+1) := by
  refine ⟨?_,?_⟩
  · simp only [Nat.add_sub_cancel]
    exact pure_iff.mp (extremal n)
  intro V p q P h op oq pq l
  by_contra f
  have z := (pure_failure op oq pq f).le_peak
  rw [show #V = n by omega] at z
  omega

noncomputable def fraction (n : ℕ) := (peak n:ℝ)/2^n

noncomputable def optimum := ⨆ n, fraction n

theorem monotone : Monotone fraction := by
  apply monotone_nat_of_le_succ
  intro n
  have z : (peak n:ℝ)*2 ≤ peak (n+1) := by exact_mod_cast (extremal n).double.le_peak
  rw [fraction,fraction,pow_succ]
  field_simp
  linarith only [z]

lemma peak_upper (n : ℕ) : fraction n < 433/512 := by
  have e : 512*(peak n:ℝ) < 433*2^n := by exact_mod_cast (extremal n).capacity
  rw [fraction,div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [e]

lemma bounded_peak : BddAbove (Set.range fraction) := by
  refine ⟨433/512,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (peak_upper n).le

theorem peak_limit : Filter.Tendsto fraction Filter.atTop (nhds optimum) :=
  tendsto_atTop_ciSup monotone bounded_peak

theorem gap_ends : target ≤ optimum ∧ optimum ≤ 433/512 := by
  refine ⟨ciSup_le (fun n => ?_),ciSup_le (fun n => (peak_upper n).le)⟩
  let m := max n 2
  have h : 2 ≤ m := le_max_right ..
  have e : Pure (m+1) (rows m) := pure_iff.mpr (failures h)
  apply le_trans (lo_mono (le_max_left n 2))
  apply le_trans _ (le_ciSup bounded_peak (m+1))
  rw [← ratio h,fraction]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr e.le_peak) (by positivity)

theorem above_optimum {V : Finset ℕ} {p q : ℕ} {P : CubeFamily ℕ}
    (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : optimum < (#(top p q V (unions P)):ℝ)/2^#V) :
    FC (insert p (insert q V)) P := by
  by_contra h
  have b := (pure_failure op oq pq h).le_peak
  exact a.not_ge (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr b) (by positivity))
    (le_ciSup bounded_peak #V))

theorem below_optimum (e : s < optimum) :
    ∃ N, ∀ n ≥ N, ∃ k, Bad (n+2) k ∧ s < (k:ℝ)/2^n := by
  have h : ∃ N, s < fraction N := by
    by_contra! k
    exact e.not_ge (ciSup_le k)
  obtain ⟨N,a⟩ := h
  exact ⟨N,fun n hn => ⟨peak n,pure_iff.mp (extremal n),a.trans_le (monotone hn)⟩⟩

theorem peak_small (l : 3 ≤ n) (h : n ≤ 10) :
    peak n = (433*2^n+511)/512-1 := by
  have g := exact_five_twelve (n:=n+2) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at g
  have a := (pure_iff.mpr g.1).le_peak
  obtain ⟨V,p,q,P,e,op,oq,pq,_,_,_,t,_,d⟩ := pure_iff.mp (extremal n)
  refine le_antisymm (Nat.le_sub_one_of_lt (lt_of_not_ge fun m => ?_)) a
  exact d (g.2 V p q P e op oq pq (m.trans_eq t.symm))

theorem gap_width :
    0 ≤ optimum - target ∧ optimum - target < 9591/10000000 := by
  exact ⟨sub_nonneg.mpr gap_ends.1,by linarith only [decimal.1,gap_ends.2]⟩

end Frankl.PairLimits
