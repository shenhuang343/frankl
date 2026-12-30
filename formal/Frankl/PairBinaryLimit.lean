module

public import Frankl.PairGridGreedy

/-!
# A nested interval and a limit of explicit non-complete face densities
-/

@[expose] public section
namespace Frankl.PairLimits
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {n k b j r : ℕ} {s t u : ℝ}

noncomputable def lo (n : ℕ) : ℝ :=
  7/8-(first n:ℝ)/(2*2^n)

noncomputable def hi (n : ℕ) : ℝ :=
  7/8-((first n:ℝ)-1)/(2*2^n)

noncomputable def target : ℝ := ⨆ n, lo n

lemma width (n : ℕ) : hi n - lo n = 1/(2:ℝ)^(n+1) := by
  rw [hi,lo,pow_succ]
  ring

lemma interval_le (n : ℕ) : lo n ≤ hi n := by
  rw [← sub_nonneg,width]
  positivity

lemma lo_step (n : ℕ) : lo n ≤ lo (n+1) := by
  have e : (first (n+1):ℝ) ≤ 2*first n := by
    exact_mod_cast (show first (n+1) ≤ 2*first n by have := progression n; omega)
  rw [lo,lo,sub_le_sub_iff_left,pow_succ]
  field_simp
  linarith only [e]

lemma hi_step (n : ℕ) : hi (n+1) ≤ hi n := by
  have e : 2*(first n:ℝ) ≤ first (n+1)+1 := by
    exact_mod_cast (show 2*first n ≤ first (n+1)+1 by have := progression n; omega)
  rw [hi,hi,sub_le_sub_iff_left,pow_succ]
  field_simp
  linarith only [e]

theorem lo_mono : Monotone lo := monotone_nat_of_le_succ lo_step

theorem hi_anti : Antitone hi := antitone_nat_of_succ_le hi_step

lemma nested (n j : ℕ) : lo n ≤ hi j := by
  rcases le_total n j with e|e
  · exact (lo_mono e).trans (interval_le j)
  exact (interval_le n).trans (hi_anti e)

lemma bounded : BddAbove (Set.range lo) := by
  refine ⟨hi 0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact nested n 0

theorem approximates (n : ℕ) : lo n ≤ target ∧ target ≤ hi n :=
  ⟨le_ciSup bounded n,ciSup_le (fun j => nested j n)⟩

theorem converges : Filter.Tendsto lo Filter.atTop (nhds target) :=
  tendsto_atTop_ciSup lo_mono bounded

lemma ratio (h : 2 ≤ n) : (rows n:ℝ)/2^(n+1) = lo n := by
  have e : 2^n = 2^(n-2)*4 := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_add,Nat.sub_add_cancel h]
  have b : first n ≤ 7*2^(n-2) := by have := first_size n;omega
  have g : (2:ℝ)^n = 2^(n-2)*4 := by exact_mod_cast e
  rw [rows,Nat.cast_sub b,lo,pow_succ,g]
  push_cast
  field_simp
  ring

theorem attained (h : 2 ≤ n) :
    ∃ k, Bad (n+3) k ∧ (k:ℝ)/2^(n+1) ≤ target ∧ target - (k:ℝ)/2^(n+1) ≤ 1/2^(n+1) := by
  refine ⟨rows n,failures h,?_⟩
  rw [ratio h,← width n]
  exact ⟨(approximates n).1,by linarith only [(approximates n).2]⟩

end Frankl.PairLimits
