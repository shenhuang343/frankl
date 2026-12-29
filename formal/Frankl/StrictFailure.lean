module

public import Frankl.BoundedSpend

/-!
# Strict payments obstruct every completeness certificate
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {y : α → ℝ} {r : ℕ}

omit [DecidableEq α] in
lemma price_le_scale {z : α → ℝ} {c : ℝ} (h : ∀ i ∈ X, z i ≤ c*y i) :
    FactorCosts.price z X ≤ c*FactorCosts.price y X := by
  rw [FactorCosts.price,FactorCosts.price,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum h)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

theorem strict_failure [Infinite α] (p : P ⊆ V.powerset) (h : V.Nonempty)
    (v : Uniform P r) (z : 0 < r) (w : ∀ i ∈ V, 0 < y i)
    (s : ∀ i ∈ V, (∑ X ∈ P with i ∈ X, DegreeBound.rate y (X.erase i)) < y i) :
    ¬FC V P := by
  intro a
  obtain ⟨f,b,e⟩ := (iff_certificate p h).mp a
  have n' (j : α) (_ : j ∈ V) : ∅ ∉ link P j := fun t => z.ne (size_on_link v t)
  have d : 0 < ∑ j ∈ V, f j := by rw [show ∑ j ∈ V, f j = 1 from b.2];norm_num
  have x : ∃ j ∈ V, 0 < f j := by
    by_contra! o
    exact d.not_ge (sum_nonpos o)
  obtain ⟨j,jv,fj⟩ := x
  obtain ⟨i,iv,m⟩ := exists_max_image V (fun k => f k/y k) h
  let c := f i/y i
  have g : 0 < c := (div_pos fj (w _ jv)).trans_le (m j jv)
  obtain ⟨u,_,k,l⟩ := necessity p b.1.1 e n' i iv
  have y' : ∀ X ∈ link P i, u X ≤ c*DegreeBound.rate y X := by
    intro X x
    have a := optimal y (ne_empty_iff_nonempty.mp (fun t => n' i iv (t ▸ x)))
    refine (k X x _ a.1 a.2.1).trans (price_le_scale (fun j b => ?_))
    have o := mem_of_mem_erase (mem_powerset.mp (link_fit p i x) (a.1 b))
    exact (div_le_iff₀ (w j o)).mp (m j o)
  have m' := l.trans (sum_le_sum y')
  rw [← mul_sum,link,sum_image (erase_inj P i)] at m'
  have e' := m'.trans_lt (mul_lt_mul_of_pos_left (s _ iv) g)
  rw [show c*y i=f i from div_mul_cancel₀ _ (w _ iv).ne'] at e'
  exact e'.false

omit [DecidableEq α] in
lemma copy_price {β : Type*} [DecidableEq β] {S : Finset α} {φ : α → β}
    {z : β → ℝ} (u : Set.InjOn φ (S : Set α)) (g : ∀ i ∈ S, z (φ i)=y i) :
    FactorCosts.price z (S.image φ) = FactorCosts.price y S := by
  rw [FactorCosts.price,FactorCosts.price,card_image_of_injOn u,sum_image u,
    sum_congr rfl g]


end Frankl.FiniteThreshold
