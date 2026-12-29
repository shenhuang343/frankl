module

public import Frankl.RelativeDelete

/-!
# Preserving a fixed fraction of each point weight
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {M N : α → α → ℝ} {y : α → ℝ} {D q R : ℝ} {a s t : ℕ}

lemma Controlled.steps (c : Controlled V M y D) (r : Rows V M y D q R)
    (x : i ∈ V) (u : j ∈ sites V M i a) : y i ≤ D^a*y j := by
  induction a generalizing j with
  | zero =>
    rw [sites,mem_singleton] at u
    rw [u,pow_zero,one_mul]
  | succ a ih =>
    rw [pow_succ,mul_assoc]
    obtain t|⟨k,t,e,b⟩ := next_iff.mp u
    · exact (ih t).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (r.unity _ (sites_in x _ _ t)).le r.bound)
        (pow_nonneg (zero_le_one.trans r.bound) _))
    exact (ih t).trans (mul_le_mul_of_nonneg_left (c _ (sites_in x _ _ t) _ e b)
      (pow_nonneg (zero_le_one.trans r.bound) _))

noncomputable def costFactor (a : ℕ) (q D : ℝ) := max ((3*q*D^2)^a) (D^(4*a+2))

noncomputable def relativeFactor (a : ℕ) (q D : ℝ) := (2*(a:ℝ)+1)*costFactor a q D

lemma Pruning.gain_mono (p : Pruning V M N y D s) (r : Rows V M y D q R)
    (x : i ∈ V) {l : ℕ} (b : t ≤ l) : gain V N y t i ≤ gain V N y l i := by
  induction l,b using Nat.le_induction with
  | base => exact le_rfl
  | succ _ _ ih => exact ih.trans (p.gain_up r x _)

lemma Pruning.propagate (p : Pruning V M N y D s) (r : Rows V M y D q R)
    (c : Controlled V M y D) (x : i ∈ V) (t : j ∈ sites V M i a)
    {H : ℝ} (u : 0 ≤ H) (h : y j ≤ H * gain V N y 1 j) :
    y i ≤ H*(D^2)^a * gain V N y (a+1) i := by
  have d := zero_le_one.trans r.bound
  have e := h.trans (mul_le_mul_of_nonneg_left (p.near r x a t 1) u)
  rw [add_comm 1] at e
  refine (c.steps r x t).trans ((mul_le_mul_of_nonneg_left e (pow_nonneg d _)).trans_eq ?_)
  rw [←pow_mul,mul_comm 2 a,pow_mul]
  ring

lemma Pruning.margin (p : Pruning V M N y D s) (r : Rows V M y D q R)
    (x : i ∈ V) (b : y i ≤ costFactor a q D * gain V N y (2*a+1) i) :
    let z := series V N y (2*a+1)
    0 < z i ∧ z i ≤ relativeFactor a q D*(z i-applyTo V N z i) := by
  let z := series V N y (2*a+1)
  rw [←telescope] at b
  have d := r.denom
  have e := r.bound
  have m : 0 < costFactor a q D := by unfold costFactor;positivity
  have f : 0 < z i-applyTo V N z i :=
    pos_of_mul_pos_right ((r.unity _ x).trans_le b) m.le
  have n : 0 ≤ applyTo V N z i := sum_nonneg fun j t =>
    mul_nonneg (p.less i x j t).1 (p.range_sum r t _).1
  refine ⟨by exact lt_of_le_of_lt n (sub_pos.mp f),?_⟩
  rw [relativeFactor,mul_assoc]
  have u := p.range_sum r x (2*a+1)
  push_cast at u
  exact u.2.trans (mul_le_mul_of_nonneg_left b (by positivity))

variable {β : Type*} [DecidableEq β] {E : Finset β} {P' : β → α → α → ℝ}

theorem Pieces.relative (h : Pieces V E P' D q)
    (r : Rows V (aggregate E P') y D q R)
    (c : Controlled V (aggregate E P') y D) (z : 0 < a) :
    ∃ F ⊆ E, (a+1)*(#E-#F) ≤ #V ∧
      ∃ p : α → ℝ, ∀ i ∈ V, 0 < p i ∧ p i ≤ relativeFactor a q D*
        (p i-∑ e ∈ F, applyTo V (P' e) p i) := by
  obtain ⟨F,f,u,k⟩ := h.drop_relative r c z
  refine ⟨F,f,u,series V (aggregate F P') y (2*a+1),fun i x => ?_⟩
  rw [← aggregate_sum]
  have p := h.after_delete (y:=y) f
  apply p.margin r x
  have l := r.denom
  have d := r.bound
  have n : 0 ≤ gain V (aggregate F P') y (2*a+1) i :=
    sub_nonneg.mpr (p.range_step r x _).2
  obtain ⟨j,t,g⟩|⟨j,t,g⟩ := k i x
  · have w := p.propagate r c x t (by positivity) g
    rw [← mul_pow] at w
    exact w.trans ((mul_le_mul_of_nonneg_left (p.gain_mono r x (show a+1 ≤ 2*a+1 by omega))
      (by positivity)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) n))
  have w := p.propagate r c x t (sq_nonneg D) g
  rw [←pow_mul,←pow_add,show 2+2*(2*a)=4*a+2 by omega] at w
  exact w.trans (mul_le_mul_of_nonneg_right (le_max_right ..) n)

end Frankl.FiniteThreshold
