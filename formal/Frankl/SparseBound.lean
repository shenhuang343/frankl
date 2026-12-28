module

public import Frankl.SparseEnergy

/-!
# The discrete degree threshold and the expansion obstruction
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r d : ℕ} {q : α → ℝ}

lemma growth (h : 4 ≤ r) : 3*r+4 ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r h u => rw [pow_succ];omega

lemma range_crit (h : 3 ≤ r) (l : r*d ≤ 2^r+r-2) : InRange r d := by
  unfold InRange
  have a : (r:ℝ)*d+2 ≤ 2^r+r := by
    have k := Nat.zero_le (2^r)
    exact_mod_cast (show r*d+2 ≤ 2^r+r by omega)
  rcases h.eq_or_lt with rfl|k
  · norm_num at l ⊢
    have z : (d:ℝ) ≤ 3 := by exact_mod_cast (show d ≤ 3 by omega)
    linarith only [z]
  have z : 3*(r:ℝ)+4 ≤ 2^r := by exact_mod_cast growth k
  linarith only [z,a,show (4:ℝ) ≤ r by exact_mod_cast k]

theorem expansion_fails (p : P ⊆ V.powerset) (u : Uniform P r) (g : AtMost V P d)
    (e : Expands P r) (h : 3 ≤ r) (l : r*d ≤ 2^r+r-2) : ¬ Pass V P := by
  rintro ⟨w,m,f⟩
  exact no_solution p u g e (range_crit h l) (by omega)
    (q:=fun i => (w i:ℝ)) (fun i _ => Nat.cast_nonneg _) (by exact_mod_cast m)
    (fun i hi => by rw [← real_score];exact_mod_cast f _ hi)

theorem expansion_incomplete [Infinite α] (v : V.Nonempty) (p : P ⊆ V.powerset)
    (u : Uniform P r) (g : AtMost V P d) (e : Expands P r) (h : 3 ≤ r)
    (l : r*d ≤ 2^r+r-2) : ¬ FC V P := by
  intro c
  obtain ⟨w,z,f⟩ := (iff_certificate p v).mp c
  exact no_solution p u g e (range_crit h l) (by omega) (fun i _ => z.1.1 i)
    (by rw [show ∑ i ∈ V, w i = 1 from z.2]; norm_num) (necessary_original f)

theorem degree_needed (p : P ⊆ V.powerset) (u : Uniform P r) (g : AtMost V P d)
    (h : 0 < r) (w : ∀ i ∈ V, 0 ≤ q i) (z : 0 < ∑ j ∈ V, q j)
    (f : Original V P q) : 2^r ≤ r*d+1 := by
  have y : ∃ i ∈ V, 0 < q i := by
    by_contra! o
    exact z.not_ge (sum_nonpos o)
  obtain ⟨j,hj,k⟩ := y
  obtain ⟨i,hi,t⟩ := exists_max_image V q ⟨j,hj⟩
  have m := k.trans_le (t _ hj)
  have e : ((2:ℝ)^r-1)*q i ≤ (r:ℝ)*d*q i := by
    refine (local_energy p w f hi u h).trans ?_
    calc
      _ ≤ ∑ _X ∈ P.filter (i ∈ ·), (r:ℝ)*q i := by
        refine sum_le_sum fun X x => ?_
        obtain ⟨a,b⟩ := mem_filter.mp x
        have s : ∑ j ∈ X.erase i, q j ≤ ∑ _j ∈ X.erase i, q i := sum_le_sum fun l o =>
          t l (mem_powerset.mp (p a) (mem_of_mem_erase o))
        rwa [sum_const,nsmul_eq_mul,card_erase_of_mem b,u _ a,Nat.add_sub_cancel] at s
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm (r:ℝ) (d:ℝ),mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast g i hi) (by positivity)
  have b := le_of_mul_le_mul_right e m
  exact_mod_cast (sub_le_iff_le_add.mp b)

theorem degree_fc [Infinite α] (v : V.Nonempty) (p : P ⊆ V.powerset) (u : Uniform P r)
    (g : AtMost V P d) (h : 0 < r) (c : FC V P) : 2^r ≤ r*d+1 := by
  obtain ⟨w,z,f⟩ := (iff_certificate p v).mp c
  exact degree_needed p u g h (fun i _ => z.1.1 i)
    (by rw [show ∑ i ∈ V, w i = 1 from z.2]; norm_num) (necessary_original f)

end Frankl.FactorCosts
