module

public import Frankl.LeafLoss

/-!
# Simultaneous failure of the restricted tests at the degree threshold
-/

@[expose] public section
namespace Frankl.SparseFailure
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


open Role
variable {r a h : ℕ} {g : α → Role}

noncomputable def trial (g : α → Role) (r a h : ℕ) :=
  let M : ℝ := a*h+r
  assign g (((a:ℝ)+1)*M+1) (a*M) 1

omit [DecidableEq α] in
lemma trial_pos (p : Params r a h) (g : α → Role) (i : α) : 0 < trial g r a h i := by
  have y : 0 < (a:ℝ) := p.apos
  have z : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by have := p.big;omega)
  unfold trial
  apply value_pos <;> positivity

lemma trial_loss (p : Params r a h) (u : Uniform P r) (b : Pattern V P r a h g)
    (hi : i ∈ V) (e : g i ≠ leaf) :
    neighbours P (trial g r a h) i < den r * trial g r a h i := by
  apply sub_neg.mp
  unfold trial
  dsimp only
  rw [margins p u b hi]
  have t : 0 < ((r:ℝ)-h)*a := mul_pos (sub_pos.mpr (by exact_mod_cast p.upper)) p.apos
  cases y : g i
  · simp only [assign,y]
    linarith only [t]
  · simp only [assign,y]
    linarith
  exact False.elim (e y)

theorem potential_incomplete [Infinite α] (v : V.Nonempty) (p : Params r a h) (u : Uniform P r)
    (b : Private V P r a g) (f : P ⊆ V.powerset) {w : α → ℝ}
    (wp : ∀ i, 0 < w i) (loss : ∀ i ∈ V, g i ≠ leaf → neighbours P w i < den r*w i) : ¬FC V P := by
  intro t
  obtain ⟨q,y,j⟩ := (iff_certificate f v).mp t
  have n : 0 ≤ q := y.1.1
  have z : 0 < r := by have := p.big;omega
  obtain ⟨i,hi,m⟩ := exists_max_image V (fun j => q j/w j) v
  let c := q i / w i
  have k (j : α) (hj : j ∈ V) : q j ≤ c*w j :=
    (div_le_iff₀ (wp _)).mp (m j hj)
  have d : 0 < c := by
    by_contra! s
    have hq := sum_nonpos (s:=V) fun a ha => (k a ha).trans
      (mul_nonpos_of_nonpos_of_nonneg s (wp a).le)
    rw [show ∑ j ∈ V, q j = 1 from y.2] at hq
    exact one_pos.not_ge hq
  have e : q i = c*w i := (div_mul_cancel₀ _ (wp i).ne').symm
  have pos : 0 < q i := by rw [e];exact mul_pos d (wp _)
  have l : g i ≠ leaf := fun h => pos.ne' (no_leaf_weight f p b
    (necessity f n j (fun a _ => link_nonempty u z a)) n hi h)
  have o : neighbours P q i ≤ c*neighbours P w i := by
    rw [neighbours,neighbours,mul_sum]
    refine sum_le_sum fun X x => ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj => k _ (mem_powerset.mp (f (mem_filter.mp x).1)
      (mem_of_mem_erase hj))
  have hq : den r * q i < c * (den r*w i) :=
    ((local_energy f (fun _ _ => n _) (necessary_original j) hi u z).trans o).trans_lt
      (mul_lt_mul_of_pos_left (loss i hi l) d)
  rw [e,mul_left_comm] at hq
  exact lt_irrefl _ hq

theorem pattern_incomplete [Infinite α] (v : V.Nonempty) (p : Params r a h) (u : Uniform P r)
    (b : Pattern V P r a h g) (f : P ⊆ V.powerset) : ¬FC V P :=
  potential_incomplete v p u ⟨b.degree,b.leaves⟩ f (trial_pos p g)
    (fun _ hi => trial_loss p u b hi)

theorem failures [Infinite α] (v : V.Nonempty) (p : Params r a h) (u : Uniform P r)
    (b : Pattern V P r a h g) (f : P ⊆ V.powerset) (l : SimpleLinks V P) :
    (AtMost V P (a+1) ∧ ¬AtMost V P a) ∧ Pass V P ∧ Vaughan V P ∧
      (h+1 < r → Equalities V P) ∧ ¬FC V P := by
  have j := vaughan_passes v p u b f l
  exact ⟨least_degree v p u b f l,restricted_passes v p u b f l,j.1,j.2,
    pattern_incomplete v p u b f⟩

end Frankl.SparseFailure
