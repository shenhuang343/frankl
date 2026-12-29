module

public import Frankl.MeanInterval

/-!
# Products on neighboring integer boxes
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {σ : Type} [Fintype σ] [DecidableEq σ] {a : ℕ}

abbrev Box (σ : Type) (a : ℕ) := σ → Fin a

def next (i : σ) (x : Box σ a) : Box σ (a+1) :=
  fun j => if j=i then (x j).succ else (x j).castSucc

omit [Fintype σ] in
lemma next_injective (i : σ) : Function.Injective (next (a:=a) i) := by
  intro x y e
  funext j
  have h := congrFun e j
  by_cases b : j=i <;> simpa [next,b] using h

noncomputable def layer (w : σ → ℝ) (x : Box σ a) := ∏ i, (w i)^(x i).val

omit [DecidableEq σ] in
lemma layer_pos {w : σ → ℝ} (h : ∀ i, 0 < w i) (x : Box σ a) :
    0 < layer w x :=
  prod_pos fun i _ => pow_pos (h i) _

lemma layer_next (w : σ → ℝ) (i : σ) (x : Box σ a) :
    layer w (next i x) = layer w x*w i := by
  have e (j : σ) : (w j)^(next i x j).val =
      (w j)^(x j).val * (if j=i then w j else 1) := by
    by_cases h : j=i <;> simp [next,h,pow_succ]
  simp only [layer,e,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]

lemma box_card (σ : Type) [Fintype σ] [DecidableEq σ] :
    Fintype.card (Box σ a) = a^Fintype.card σ := by
  unfold Box
  rw [Fintype.card_fun,Fintype.card_fin]

lemma box_limit {m n : ℝ} {d : ℕ}
    (h : ∀ a : ℕ, m*(a:ℝ)^d ≤ n*((a:ℝ)+1)^d) :
    m ≤ n := by
  have t := ((tendsto_natCast_div_add_atTop (1:ℝ)).pow d).const_mul m
  rw [one_pow,mul_one] at t
  refine le_of_tendsto t (Filter.Eventually.of_forall fun a => ?_)
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact h a

end Frankl.FiniteThreshold
