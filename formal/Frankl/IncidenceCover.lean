module

public import Frankl.SpectralError

/-!
# An obstruction to completeness preserved by every incidence cover
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β : Type*} {L : Finset β} {M : β → β → ℝ} {π : α → β}
  {r : ℕ} {f g q : α → ℝ}

def Covers (V : Finset α) (P : CubeFamily α) (L : Finset β) (M : β → β → ℝ) (π : α → β) :=
  (∀ i ∈ V, π i ∈ L) ∧ ∀ i ∈ V, ∀ y : β → ℝ,
    (∑ X ∈ P with i ∈ X, ∑ j ∈ X.erase i, y (π j)) = applyTo L M y (π i)

lemma symmetric_edge (X : Finset α) (f g : α → ℝ) :
    ∑ i ∈ X, f i * (∑ j ∈ X.erase i, g j) =
      (∑ i ∈ X, f i)*(∑ i ∈ X, g i) - ∑ i ∈ X, f i*g i := by
  rw [sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase X g hi]
  ring

lemma symmetric_family (p : P ⊆ V.powerset) (f g : α → ℝ) :
    ∑ i ∈ V, f i * (∑ X ∈ P with i ∈ X, ∑ j ∈ X.erase i, g j) =
      ∑ i ∈ V, g i * (∑ X ∈ P with i ∈ X, ∑ j ∈ X.erase i, f j) := by
  simp only [mul_sum]
  rw [incidence p (fun X i => ∑ j ∈ X.erase i, f i*g j),
    incidence p (fun X i => ∑ j ∈ X.erase i, g i*f j)]
  refine sum_congr rfl fun X _ => ?_
  simp only [← mul_sum,symmetric_edge]
  rw [mul_comm, sum_congr rfl (show ∀ i ∈ X, f i*g i = g i*f i from fun _ _ => mul_comm _ _)]

omit [DecidableEq α] in
lemma fold_weight (p : ∀ i ∈ V, π i ∈ L) (q : α → ℝ) :
    ∃ y : β → ℝ, (∀ f : β → ℝ, (∑ i ∈ V, q i*f (π i)) = productSum L y f) ∧
      ((∀ i ∈ V, 0 ≤ q i) → (∀ j ∈ L, 0 ≤ y j)) := by
  classical
  refine ⟨fun j => ∑ i ∈ V with π i = j, q i,?_,?_⟩
  · intro f
    unfold productSum
    simp only [sum_mul,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp [p i hi]
  exact fun g _ _ => sum_nonneg fun i hi => g i (mem_filter.mp hi).1



lemma cover_form (c : Covers V P L M π) (p : P ⊆ V.powerset) (u : Uniform P r)
    (z : 0 < r) (v : ∀ i ∈ V, 0 ≤ q i) (d : 0 < ∑ i ∈ V, q i) (o : Original V P q) :
    ∃ y : β → ℝ, 0 < squares y L ∧ 0 ≤ quadratic L M (den r) y := by
  obtain ⟨y,g,t⟩ := fold_weight c.1 q
  have b := g (fun _ => 1)
  simp only [productSum,mul_one] at b
  have x : ∃ j ∈ L, y j ≠ 0 := by
    by_contra! h
    rw [sum_eq_zero h] at b
    exact d.ne' b
  obtain ⟨j,hj,k⟩ := x
  refine ⟨y,sum_pos' (fun _ _ => sq_nonneg _) ⟨j,hj,sq_pos_of_ne_zero k⟩,?_⟩
  have a := sum_le_sum (s:=V) fun i hi => mul_le_mul_of_nonneg_left
    (local_energy p v o hi u z) (t v _ (c.1 i hi))
  rw [symmetric_family p (fun i => y (π i)) q] at a
  rw [sum_congr (rfl : V = V) (f:=fun i => q i*∑ X ∈ P with i ∈ X, ∑ j ∈ X.erase i, y (π j))
    (g:=fun i => q i * applyTo L M y (π i))
    (fun i hi => by rw [c.2 i hi y]),g] at a
  have m : ∑ i ∈ V, y (π i)*(((2:ℝ)^r-1)*q i) = den r*squares y L := by
    rw [← pair_diag,← g y,mul_sum]
    exact sum_congr rfl fun i _ => by unfold den;ring
  rw [m] at a
  rw [quad_sub]
  exact sub_nonneg.mpr a

theorem cover_nonFC [Infinite α] (h : V.Nonempty) (c : Covers V P L M π)
    (p : P ⊆ V.powerset) (u : Uniform P r) (z : 0 < r)
    (b : ∀ y, 0 < squares y L → quadratic L M (den r) y < 0) :
    ¬Pass V P ∧ ¬FC V P := by
  have g : ∀ q, (∀ i ∈ V, 0 ≤ q i) → 0 < ∑ i ∈ V, q i → Original V P q → False := by
    intro q v d o
    obtain ⟨y,a,t⟩ := cover_form c p u z v d o
    exact (b y a).not_ge t
  constructor
  · rintro ⟨q,t,o⟩
    exact g (fun i => q i) (fun _ _ => Nat.cast_nonneg _) (by exact_mod_cast t)
      (fun i hi => by rw [← real_score];exact_mod_cast o i hi)
  intro a
  obtain ⟨q,w,i⟩ := (iff_certificate p h).mp a
  exact g q (fun i _ => w.1.1 i) (by rw [show ∑ i ∈ V, q i = 1 from w.2];norm_num)
    (necessary_original i)

theorem residual_obstruction [Infinite α] (h : V.Nonempty) (s : Covers V P L M π)
    (p : P ⊆ V.powerset) (u : Uniform P r) (z : 0 < r)
    (a : SelfAdjointOn L M) {c : ℝ} {w : β → ℝ} (b : 0 < c)
    (t : HasGap L M (den r) c (applyTo L M w)) (j : 0 < squares (applyTo L M w) L)
    (g : let e := residual L M (den r) w
         c*((den r)^2*quadratic L M (den r) w + den r*squares e L +
           productSum L e (applyTo L M e)) + squares (applyTo L M e) L < 0) :
    ¬Pass V P ∧ ¬FC V P :=
  cover_nonFC h s p u z (fun _ => negative_form a b t j g)


end Frankl.DegreeBound
