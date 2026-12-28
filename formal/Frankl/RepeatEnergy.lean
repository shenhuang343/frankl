module

public import Frankl.HeightRepeat

/-!
# Integrating the count over squared weights
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r : ℕ} {c : Finset α → α} {q : α → ℝ}

noncomputable def band (V : Finset α) (q : α → ℝ) (t : ℝ) :=
  V.filter fun i => t ≤ q i ^ 2

lemma weighted_count (x : X ⊆ V) {T : Finset ℝ} {u : ℝ → ℝ}
    (o : ∀ i ∈ V, (∑ t ∈ T, if t ≤ q i ^ 2 then u t else 0) = q i ^ 2) :
    ∑ t ∈ T, u t * (#(X ∩ band V q t):ℝ) = squares q X := by
  calc
    _ = ∑ t ∈ T, ∑ i ∈ X, if t ≤ q i ^ 2 then u t else 0 := by
      refine sum_congr rfl fun t _ => ?_
      have h : X ∩ band V q t = X.filter (fun i => t ≤ q i ^ 2) := by
        ext j
        simp only [band,mem_inter,mem_filter]
        exact and_congr_right fun y => and_iff_right (x y)
      rw [h,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [sum_comm,squares]
      exact sum_congr rfl fun i hi => o i (x hi)

theorem repeat_bound (u : Uniform P r) (e : Expands P r) (v : Choice P q c)
    (p : P ⊆ V.powerset) :
    39*(∑ X ∈ P, squares q (X.erase (c X))) ≤ 40*squares q V := by
  obtain ⟨T,a,g,j,_⟩ := positive_steps V (fun i => q i ^ 2) (fun _ _ => sq_nonneg _)
  have k (t : ℝ) : V ∩ band V q t = band V q t := inter_eq_right.mpr (filter_subset ..)
  have m : ∑ X ∈ P, squares q (X.erase (c X)) =
      ∑ t ∈ T, a t * (∑ X ∈ P, (#(X.erase (c X) ∩ band V q t):ℝ)) := by
    simp only [mul_sum]
    rw [sum_comm (s:=T)]
    exact sum_congr rfl fun X y =>
      (weighted_count ((erase_subset _ X).trans (mem_powerset.mp (p y))) j).symm
  rw [m,← weighted_count (Subset.rfl : V ⊆ V) j,mul_sum,mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [k,mul_left_comm,mul_left_comm (40:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (g t ht).2
  exact_mod_cast (height_count u e v p t)

end Frankl.FactorCosts
