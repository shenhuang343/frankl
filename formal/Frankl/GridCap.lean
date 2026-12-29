module

public import Frankl.GridFeed

/-!
# The grid supremum is the minimum cap of a finite price problem
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r M : ℕ} {v : ℝ} {p : Fin M → ℝ}

lemma grid_limits (h : 2 ≤ r) (z : 0 < M) : Limits r (tick M) (gridMean r M) := by
  intro ι α β σ _ _ _ _ _ _ _ _ _ p f
  rw [← div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=α))]
  apply le_csSup (s:=gridValues r M) ⟨threshold r,fun _ u =>
    local_upper h (grid_subset r M u)⟩
  exact Or.inr ⟨ι,α,β,σ,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,p.reduced,
    p.grid_after z f,rfl⟩

lemma grid_lower (z : 0 < M) (u : Limits r (tick M) v) (a : 0 ≤ v) :
    gridMean r M ≤ v := by
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  rintro _ (rfl|⟨ι,α,β,σ,_,_,_,_,_,_,_,_,_,s,h,rfl⟩)
  · exact a
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=α))]
  exact u s (s.feed_grid z h)

def GridPrice (r : ℕ) (p : Fin M → ℝ) (v : ℝ) :=
  (∀ a, 0 ≤ p a ∧ p a ≤ v) ∧
    (∀ i j l : Fin M, i.val+j.val=l.val → p i+p j ≤ p l) ∧
    ∀ e : LabelRow r (tick M), (r:ℝ)+1 ≤ e.demand.total p

lemma restrict_grid {g : ℝ → ℝ} (a : SuperPrice r (tick M) g v) :
    GridPrice r (g ∘ tick M) v := by
  refine ⟨fun i => a.1 _ (tick_pos i) (tick_lt i),?_,a.2.2⟩
  intro i j l e
  have b : tick M i+tick M j=tick M l := by
    rw [tick,tick,tick,← add_div,← e,Nat.cast_add]
  simp only [Function.comp_apply]
  rw [← b]
  exact a.2.1 _ _ (tick_pos _) (tick_pos _) (b.trans_lt (tick_lt l))

omit [DecidableEq α] in
lemma grid_super (a : GridPrice r p v) (q : α → Fin M) (h : ∑ i ∈ S, (q i).val < M) :
    (∑ i ∈ S, p (q i)) ≤ p ⟨_,h⟩ := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact (a.1 _).1
  | @insert i S o ih =>
    have t : ∑ j ∈ S, (q j).val < M := by
      rw [sum_insert o] at h
      omega
    rw [sum_insert o]
    refine (add_le_add_right (ih t) _).trans (a.2.1 _ _ _ ?_)
    exact (sum_insert (f:=fun j => (q j).val) o).symm

lemma price_of_grid (z : 0 < M) (a : GridPrice r p v) : Prices r (tick M) p v := by
  refine ⟨⟨fun i => (a.1 i).1,fun i => (a.1 i).2⟩,a.2.2,fun x => ?_⟩
  have l := (tick_sum z univ x.val.draw).mp x.property
  exact (grid_super a _ l).trans (a.1 _).2

theorem grid_minimum (h : 2 ≤ r) (z : 0 < M) :
    IsLeast {v | ∃ p : Fin M → ℝ, GridPrice r p v} (gridMean r M) := by
  obtain ⟨g,e⟩ := (super_iff tick_pos tick_lt).mp (grid_limits h z)
  refine ⟨⟨_,restrict_grid e⟩,?_⟩
  rintro w ⟨p,u⟩
  have t := u.1 ⟨0,z⟩
  exact grid_lower z (limits_of_price (price_of_grid z u)) (t.1.trans t.2)

end Frankl.FiniteThreshold
