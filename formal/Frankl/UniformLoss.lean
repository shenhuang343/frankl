module

public import Frankl.GridValue

/-!
# Failure of a price test implies a finite uniform violation
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : Type} {E : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
  {L : E → T → ℝ} {u b : ℝ}

omit [DecidableEq T] [Nonempty T] in
lemma payment_cont (f : T → ℝ) : Continuous (fun p : T → ℝ => ∑ i, p i*f i) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

lemma finite_loss
    (h : ∀ p ∈ simplex univ, ∃ j : E, (∑ i, p i*L j i) < 0) :
    ∃ F : Finset E, F.Nonempty ∧ ∃ u : ℝ, 0 < u ∧
      ∀ p ∈ simplex univ, ∃ j ∈ F, (∑ i, p i*L j i) ≤ -u := by
  let f := fun (j : E) (p : T → ℝ) => ∑ i, p i*L j i
  let U := fun j => {p | f j p < 0}
  have m : simplex (univ : Finset T) ⊆ ⋃ j, U j := by
    intro p x
    exact Set.mem_iUnion.mpr (h p x)
  obtain ⟨F,z⟩ := (simplex_compact univ).elim_finite_subcover U
    (fun j => isOpen_lt (payment_cont (L j)) continuous_const) m
  have v : ∀ p ∈ simplex univ, ∃ j ∈ F, f j p < 0 := by
    intro p x
    obtain ⟨j,e⟩ := Set.mem_iUnion.mp (z x)
    obtain ⟨y,g⟩ := Set.mem_iUnion.mp e
    exact ⟨j,y,g⟩
  have d := simplex_nonempty (univ_nonempty (α:=T))
  obtain ⟨p,x⟩ := d
  obtain ⟨j,a,_⟩ := v p x
  have e : F.Nonempty := ⟨j,a⟩
  have c : Continuous (F.inf' e f) :=
    Continuous.finset_inf' e (fun j _ => payment_cont (L j))
  obtain ⟨q,t,w⟩ := (simplex_compact univ).exists_isMaxOn ⟨p,x⟩ c.continuousOn
  obtain ⟨j,l,b⟩ := v q t
  refine ⟨F,e,-(F.inf' e f q),neg_pos.mpr ?_,?_⟩
  · rw [Finset.inf'_apply]
    exact (Finset.inf'_le (fun j => f j q) l).trans_lt b
  intro y g
  have r : F.inf' e f y ≤ F.inf' e f q := w g
  rw [Finset.inf'_apply (b:=y)] at r
  obtain ⟨i,s,k⟩ := exists_mem_eq_inf' e fun i => f i y
  rw [k] at r
  rw [neg_neg]
  exact ⟨i,s,r⟩


omit [DecidableEq T] [Nonempty T] in
lemma unscaled_loss {F : Finset E} (l : F.Nonempty)
    (h : ∀ p ∈ simplex univ, ∃ j ∈ F, (∑ i, p i*L j i) ≤ -u)
    (z : T → ℝ) (g : ∀ i, 0 ≤ z i) :
    ∃ j ∈ F, ∑ i, z i*(L j i+u) ≤ 0 := by
  let S := ∑ i, z i
  have a (i : T) : z i ≤ S := single_le_sum (fun j _ => g j) (mem_univ i)
  by_cases b : 0 < S
  · have w : (fun i => z i/S) ∈ simplex univ := by
      refine ⟨⟨fun i => div_nonneg (g i) b.le,fun i => (div_le_one b).mpr (a i)⟩,?_⟩
      simp only [Set.mem_ofPred_eq,← sum_div]
      exact div_self b.ne'
    obtain ⟨j,r,k⟩ := h _ w
    simp only [div_mul_eq_mul_div,← sum_div,div_le_iff₀ b] at k
    refine ⟨j,r,?_⟩
    rw [show (∑ i, z i * (L j i+u)) = ∑ i, (z i*L j i+z i*u) from
      sum_congr rfl (fun _ _ => mul_add ..),sum_add_distrib,← sum_mul]
    unfold S at k
    linarith only [k]
  obtain ⟨j,x⟩ := l
  have e (i : T) : z i=0 := le_antisymm ((a i).trans (not_lt.mp b)) (g i)
  exact ⟨j,x,by simp [e]⟩

theorem bounded_loss
    (h : ∀ p ∈ simplex univ, ∃ j : E, (∑ i, p i*L j i) < 0) :
    ∃ u b : ℝ, 0 < u ∧ 0 ≤ b ∧ ∀ z : T → ℝ, (∀ i, 0 ≤ z i) →
      ∃ j : E, (∑ i, z i*(L j i+u)) ≤ 0 ∧ (∑ i, (L j i+u)^2) ≤ b := by
  obtain ⟨F,f,u,g,e⟩ := finite_loss h
  obtain ⟨m,_,d⟩ := exists_max_image F (fun j => ∑ i, (L j i+u)^2) f
  refine ⟨u,_,g,sum_nonneg (s:=univ) (fun i _ => sq_nonneg (L m i+u)),?_⟩
  intro z a
  obtain ⟨j,x,q⟩ := unscaled_loss f e z a
  exact ⟨j,q,d j x⟩

end Frankl.FiniteThreshold
