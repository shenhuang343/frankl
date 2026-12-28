module

public import Frankl.FaceNetwork

/-!
# The original restricted tests and strict negative witnesses
-/

@[expose] public section
namespace Frankl.Restricted
open Finset LocalWeights StopEvents Classes SingleFace

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- The complemented family deleted by the restricted test at i. -/
noncomputable def event (V : Finset α) (P : CubeFamily α) (i : α) :=
  avoid V P ∅ i

noncomputable def netScore (V : Finset α) (P : CubeFamily α) (w : α → ℕ) (i : α) : ℤ :=
  ∑ j ∈ V, (w j : ℤ) *
    (2*(#((event V P i).filter (j ∈ ·)) : ℤ) - #(event V P i))

def Pass (V : Finset α) (P : CubeFamily α) : Prop :=
  ∃ w : α → ℕ, 0 < ∑ j ∈ V, w j ∧ ∀ i ∈ V, 0 ≤ netScore V P w i

lemma real_score (V : Finset α) (P : CubeFamily α) (w : α → ℕ) (i : α) :
    (netScore V P w i : ℝ) = score V (fun j => (w j : ℝ)) (event V P i) := by
  simp [netScore,score,mark_eq]

lemma event_fit (hi : i ∈ V) (P : CubeFamily α) :
    event V P i ⊆ V.powerset := part hi (filter_subset ..)

lemma standard (hi : i ∈ V) (P : CubeFamily α) (w : α → ℕ) :
    (netScore V P w i : ℝ) =
      score V (fun j => (w j : ℝ)) (model V (event V P i)) := by
  rw [real_score,score,score]
  exact sum_congr rfl fun j hj => by rw [model_mark (event_fit hi P) hj]

lemma ordinary (hi : i ∈ V) (p : P ⊆ V.powerset) :
    model V (event V P i) = V.powerset.filter fun X =>
      i ∉ X ∨ ∃ Y ∈ P, i ∈ Y ∧ Y ⊆ X := by
  ext X
  rw [mem_model (event_fit hi P),mem_filter,mem_powerset]
  refine and_congr_right fun x => ?_
  by_cases k : i ∈ X
  · have e : V \ X ∈ (V.erase i).powerset :=
      mem_powerset.mpr (subset_erase.mpr ⟨sdiff_subset,fun h => (mem_sdiff.mp h).2 k⟩)
    simp only [event,avoid,mem_filter,e,true_and,union_empty,not_not,k,not_true_eq_false,false_or]
    refine exists_congr fun Y => and_congr_right fun y => and_congr_right fun _ => ?_
    rw [disjoint_left]
    exact ⟨fun a j hj => by_contra fun b =>
      a (mem_sdiff.mpr ⟨mem_powerset.mp (p y) hj,b⟩) hj,
      fun a _ h g => (mem_sdiff.mp h).2 (a g)⟩
  exact iff_of_true (fun y => (subset_erase.mp (mem_powerset.mp (mem_filter.mp y).1)).2
    (mem_sdiff.mpr ⟨hi,k⟩)) (Or.inl k)


/-- If all the selected tests have negative score against the same positive
potential, no nonzero common weight can satisfy all of them. -/
lemma ratio (v : V.Nonempty) {w q : α → ℝ}
    (a : ∀ j ∈ V, 0 < w j) (u : q ∈ simplex V)
    {G : α → CubeFamily α}
    (m : ∀ i ∈ V, Simple V P i (G i)) (h : ∀ i ∈ V, score V w (G i) < 0) :
    ∃ i ∈ V, score V q (G i) < 0 := by
  obtain ⟨i,hi,t⟩ := exists_max_image V (fun j => q j/w j) v
  let r := q i/w i
  have b (j : α) (hj : j ∈ V) : q j ≤ r*w j := (div_le_iff₀ (a _ hj)).mp (t j hj)
  have z : 0 < r := by
    by_contra! d
    have p := sum_nonpos fun j hj => (b j hj).trans (mul_nonpos_of_nonpos_of_nonneg d (a _ hj).le)
    rw [show ∑ j ∈ V, q j = 1 from u.2] at p
    exact one_pos.not_ge p
  refine ⟨i,hi,lt_of_le_of_lt ?_ (mul_neg_of_pos_of_neg z (h i hi))⟩
  rw [score,score,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  by_cases e : j = i
  · subst j
    rw [show r*w i = q i from div_mul_cancel₀ _ (a _ hi).ne']
  exact mul_le_mul_of_nonneg_right (b j hj) ((m i hi).others hj e)

lemma canonical (hi : i ∈ V) (p : P ⊆ V.powerset) :
    Simple V P i (model V (event V P i)) :=
  ⟨fit,model_joined hi (filter_subset ..) (rising V P ∅ i),
    includes hi p Subset.rfl, lower_face hi (filter_subset ..)⟩

theorem strict_negative [Infinite α] (v : V.Nonempty) (p : P ⊆ V.powerset)
    (w : α → ℕ) (a : ∀ i ∈ V, 0 < w i)
    (h : ∀ i ∈ V, netScore V P w i < 0) : ¬ FC V P := by
  intro f
  obtain ⟨q,u,t⟩ := (iff_certificate p v).mp f
  obtain ⟨i,hi,b⟩ := ratio v (w:=fun j => (w j : ℝ))
    (fun j hj => by exact_mod_cast a _ hj) u
    (G:=fun i => model V (event V P i)) (fun _ hi => canonical hi p)
    fun j hj => by rw [← standard hj]; exact_mod_cast h _ hj
  have r := (reduction p (fun j _ => u.1.1 j)).mp (sufficient (fun j _ => u.1.1 j) t)
  have l := canonical hi p
  exact b.not_ge (r _ l.fit l.closed l.includes ⟨i,hi,l.full⟩)

end Frankl.Restricted
