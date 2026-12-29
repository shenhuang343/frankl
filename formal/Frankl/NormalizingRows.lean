module

public import Frankl.RelativeGain

/-!
# Relative margins without an initial bound on the weights
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β : Type*} [DecidableEq β] {E F L : Finset β} {M : β → α → α → ℝ}
  {y : α → ℝ} {D q R : ℝ} {a : ℕ}

omit [DecidableEq α] in
lemma apply_scale (V : Finset α) (M : α → α → ℝ) (y : α → ℝ) (i : α) (b : ℝ) :
    applyTo V M (fun j => b*y j) i = b*applyTo V M y i := by
  simp only [applyTo,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

omit [DecidableEq α] [DecidableEq β] in
lemma Pieces.normalize (h : Pieces V E M D q) (v : V.Nonempty)
    (d : 1 ≤ D) (l : 1 ≤ q) (u : ∃ n : ℤ, q=n)
    (p : ∀ i ∈ V, 0 < y i) (c : Controlled V (aggregate E M) y D)
    (w : ∀ i ∈ V, applyTo V (aggregate E M) y i < y i) :
    ∃ f R, Rows V (aggregate E M) f D q R ∧ Controlled V (aggregate E M) f D := by
  obtain ⟨m,b,a⟩ := exists_min_image V y v
  obtain ⟨n,_,g⟩ := exists_max_image V y v
  have t := p m b
  let f (i : α) := (y m)⁻¹*y i
  refine ⟨f,f n,h.rows l u d (fun i x => ⟨?_,?_⟩) ?_,?_⟩
  · unfold f
    rw [← div_eq_inv_mul]
    exact (one_le_div t).mpr (a i x)
  · exact mul_le_mul_of_nonneg_left (g i x) (inv_nonneg.mpr t.le)
  · intro i x
    unfold f
    rw [apply_scale]
    exact mul_lt_mul_of_pos_left (w _ x) (inv_pos.mpr t)
  intro i x j z e
  unfold f
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (c _ x _ z e) (inv_nonneg.mpr t.le)


end Frankl.FiniteThreshold
