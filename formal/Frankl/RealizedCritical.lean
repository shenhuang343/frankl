module

public import Frankl.EqualIncidence

/-!
# A positive eigenvector and deletion minimality of each realization
-/

@[expose] public section
namespace Frankl.FourLevels
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound Critical

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {q : Index} (u : Realization q V P)

noncomputable def Realization.weight (i : α) := q.mass (u.mark i)

lemma Realization.range (a : Good q) (i : α) :
    q.x ≤ u.weight i ∧ 3*u.weight i ≤ 4*q.x :=
  (a.bounds (u.mark i)).2.2

lemma Realization.positive (a : Good q) (i : α) : 0 < u.weight i :=
  lt_of_lt_of_le (by linarith only [a.x,a.F]) (u.range a i).1

lemma Realization.ratios (a : Good q) : Comparable V u.weight := by
  intro i _ j _
  linarith only [(u.range a i).2,(u.range a j).1,u.positive a j]

lemma Realization.mass_sum (h : X ∈ P) : ∑ i ∈ X, u.weight i = q.total (u.kind X) := by
  have e := (u.edges X h).affine_sum q.x q.F 1
  simp only [one_mul] at e
  unfold Realization.weight Index.mass Index.total Index.base
  rw [e]
  ring

lemma Realization.neighbor_sum (h : X ∈ P) (s : i ∈ X) :
    ∑ j ∈ X.erase i, u.weight j =
      q.base-u.weight i+q.F*digit (u.kind X).1+1*digit (u.kind X).2 := by
  have b := sum_erase_add _ u.weight s
  rw [u.mass_sum h,Index.total] at b
  linarith only [b]

lemma Realization.tight (a : Good q) {r : ℕ} (e : q.D = den r) : Tight V P r u.weight := by
  intro i hi
  have h := (u.points i hi).affine_sum (q.base-u.weight i) q.F 1
  unfold neighbours
  rw [sum_congr rfl (fun X x => u.neighbor_sum (mem_filter.mp x).1 (mem_filter.mp x).2),h]
  change _ = den r*u.weight i
  rw [← e,Realization.weight]
  linarith only [a.eigen (u.mark i)]

include u

theorem Realization.minimal [Infinite α] (a : Good q) {r : ℕ}
    (g : q.k = (r:ℝ)+1) (e : q.D=den r) :
    FC V P ∧ ∀ H ⊂ P, ¬Pass (H.biUnion id) H ∧ ¬FC (H.biUnion id) H := by
  have z : (0:ℝ) < r := by linarith only [a.k,g]
  exact tight_minimal u.inhabited u.fit (u.uniform g) (by exact_mod_cast z)
    (fun i _ => u.positive a i) (u.tight a e) u.connected u.linear
    (fun i => (u.positive a i).le) (u.ratios a)

lemma Realization.two (a : Good q) (hi : i ∈ V) :
    1 < #(P.filter (i ∈ ·)) := by
  have h : (1:ℝ) < #(P.filter (i ∈ ·)) := by
    rw [(u.points i hi).size,Index.deg]
    rcases digit_bit (u.mark i).1 with t|t <;> linarith only [a.degree,t]
  exact_mod_cast h

lemma Realization.support (a : Good q) : P.biUnion id = V := by
  apply Subset.antisymm (support_mono u.fit)
  intro i hi
  obtain ⟨X,h,_,_,_⟩ := one_lt_card.mp (u.two a hi)
  exact mem_biUnion.mpr ⟨X,(mem_filter.mp h).1,(mem_filter.mp h).2⟩

lemma Realization.support_erase (a : Good q) (E : Finset α) :
    (P.erase E).biUnion id = V := by
  apply Subset.antisymm (support_mono ((erase_subset E P).trans u.fit))
  intro i hi
  obtain ⟨X,x,Y,y,d⟩ := one_lt_card.mp (u.two a hi)
  by_cases h : X=E
  · exact mem_biUnion.mpr ⟨Y,mem_erase.mpr ⟨h ▸ d.symm,(mem_filter.mp y).1⟩,
      (mem_filter.mp y).2⟩
  exact mem_biUnion.mpr ⟨X,mem_erase.mpr ⟨h,(mem_filter.mp x).1⟩,(mem_filter.mp x).2⟩

lemma Realization.restrict (h : H ⊆ P) : SimpleLinks V H := by
  intro i hi j hj
  apply le_trans _ (u.linear i hi j hj)
  apply card_le_card
  exact filter_subset_filter _ (image_mono (fun X : Finset α => X.erase i)
    (filter_subset_filter (fun X => i ∈ X) h))

lemma Realization.nonempty (a : Good q) : P.Nonempty := by
  obtain ⟨i,hi⟩ := u.inhabited
  obtain ⟨X,x,_,_,_⟩ := one_lt_card.mp (u.two a hi)
  exact ⟨X,(mem_filter.mp x).1⟩

end Frankl.FourLevels
