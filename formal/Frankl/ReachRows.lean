module

public import Frankl.IntegralSlack

/-!
# Bounded reachability and small closed sets
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {M : α → α → ℝ} {s : ℕ}

noncomputable def nextSet (V : Finset α) (M : α → α → ℝ) (S : Finset α) :=
  S ∪ S.biUnion fun i => V.filter fun j => 0 < M i j

noncomputable def sites (V : Finset α) (M : α → α → ℝ) (i : α) : ℕ → Finset α
  | 0 => {i}
  | r+1 => nextSet V M (sites V M i r)

lemma next_iff : j ∈ nextSet V M S ↔ j ∈ S ∨ ∃ i ∈ S, j ∈ V ∧ 0 < M i j := by
  simp only [nextSet,mem_union,mem_biUnion,mem_filter]

lemma starts (V : Finset α) (M : α → α → ℝ) (i : α) (s : ℕ) :
    i ∈ sites V M i s := by
  induction s with
  | zero => exact mem_singleton_self ..
  | succ s ih => exact next_iff.mpr (Or.inl ih)

lemma sites_in (h : i ∈ V) (M : α → α → ℝ) (s : ℕ) : sites V M i s ⊆ V := by
  induction s with
  | zero => exact singleton_subset_iff.mpr h
  | succ s ih =>
    intro j x
    obtain a|⟨_,_,b,_⟩ := next_iff.mp x
    · exact ih a
    exact b

lemma short_closed (h : #(sites V M i s) ≤ s) :
    nextSet V M (sites V M i s) = sites V M i s := by
  induction s with
  | zero => simp [sites] at h
  | succ s ih =>
    have a : sites V M i s = sites V M i (s+1) := by
      by_cases k : #(sites V M i s) ≤ s
      · exact (ih k).symm
      exact eq_of_subset_of_card_le (fun _ x => next_iff.mpr (Or.inl x)) (by omega)
    rw [← a]
    exact a.symm



variable {N : α → α → ℝ} {y : α → ℝ} {D q R : ℝ}

structure Rows (V : Finset α) (M : α → α → ℝ) (y : α → ℝ) (D q R : ℝ) : Prop where
  denom : 1 ≤ q
  exact : ∃ t : ℤ, q = t
  entries : ∀ i ∈ V, ∀ j ∈ V, ∃ t : ℤ, q*M i j = t
  bound : 1 ≤ D
  weight : ∀ i ∈ V, 1 ≤ y i ∧ y i ≤ R
  positive : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ M i j
  step : ∀ i ∈ V, ∀ j ∈ V, 0 < M i j → 1 ≤ D*M i j
  strict : ∀ i ∈ V, applyTo V M y i < y i

structure Pruning (V : Finset α) (M N : α → α → ℝ) (y : α → ℝ) (D : ℝ)
    (s : ℕ) : Prop where
  less : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ N i j ∧ N i j ≤ M i j
  meet : ∀ i ∈ V, s < #(sites V M i s) →
    ∃ j ∈ sites V M i s, 1 ≤ D*(y j-applyTo V N y j)

omit [DecidableEq α] in
lemma row_mono {f g : α → ℝ}
    (u : ∀ j ∈ V, 0 ≤ N i j ∧ N i j ≤ M i j)
    (w : ∀ j ∈ V, 0 ≤ f j ∧ f j ≤ g j) :
    applyTo V N f i ≤ applyTo V M g i :=
  sum_le_sum fun j hj => mul_le_mul (u j hj).2 (w j hj).2 (w j hj).1
    ((u j hj).1.trans (u j hj).2)

omit [DecidableEq α] in
lemma Rows.unity (r : Rows V M y D q R) (i : α) (h : i ∈ V) : 0 < y i :=
  lt_of_lt_of_le zero_lt_one (r.weight i h).1

lemma Pruning.initial (p : Pruning V M N y D s) (r : Rows V M y D q R) (h : i ∈ V) :
    applyTo V N y i ≤ applyTo V M y i :=
  row_mono (p.less i h) fun j x => ⟨(r.unity j x).le,le_rfl⟩

theorem Pruning.nearby (p : Pruning V M N y D s) (r : Rows V M y D q R)
    (h : i ∈ V) :
    ∃ j ∈ sites V M i s, 1 ≤ (3*q)^s*D*(y j-applyTo V N y j) := by
  have a := r.denom
  have d := r.bound
  have t : 1 ≤ (3*q)^s := one_le_pow₀ (by linarith)
  rcases le_or_gt #(sites V M i s) s with g|g
  · have f : ∀ i' ∈ sites V M i s, ∀ j ∈ V, 0 < M i' j → j ∈ sites V M i s := by
      intro i' u j hj b
      exact short_closed g ▸ (show j ∈ nextSet V M (sites V M i s) from
        next_iff.mpr (Or.inr ⟨i',u,hj,b⟩))
    obtain ⟨j,x,b⟩ := closed_waste ⟨i,starts V M i s⟩ g (sites_in h M s) r.denom r.exact
      r.entries r.positive (fun j u => (r.weight j u).1) r.strict f
    have hj := sites_in h M s x
    refine ⟨j,x,b.trans (mul_le_mul (le_mul_of_one_le_right (by linarith) d)
      (sub_le_sub_left (p.initial r hj) _) (sub_nonneg.mpr (r.strict j hj).le)
      (by positivity))⟩
  obtain ⟨j,x,b⟩ := p.meet i h g
  refine ⟨j,x,?_⟩
  rw [mul_assoc]
  exact one_le_mul_of_one_le_of_one_le t b


end Frankl.FiniteThreshold
