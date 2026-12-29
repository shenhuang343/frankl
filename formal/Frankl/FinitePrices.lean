module

public import Frankl.GridCap

/-!
# A finite family of integer row inequalities for the grid problem
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r M : ℕ} {v : ℝ} {p : Fin M → ℝ}

lemma demand_bound (e : LabelRow r (tick M)) (i : Fin M) :
    e.demand.count i < r+2 := by
  have b : e.demand.count i ≤ Fintype.card e.demand.slots := card_le_univ _
  have t := card_le_univ e.live
  change e.demand.count i ≤ Fintype.card (↥e.live) at b
  rw [Fintype.card_coe] at b
  rw [e.size] at t
  omega

noncomputable def integerRow (e : LabelRow r (tick M)) (i : Fin M) : Fin (r+2) :=
  ⟨e.demand.count i,demand_bound e i⟩

open scoped Classical in
noncomputable def validCodes (r M : ℕ) : Finset (Fin M → Fin (r+2)) :=
  univ.filter fun w => ∃ e : LabelRow r (tick M), integerRow e=w

lemma code_iff {w : Fin M → Fin (r+2)} :
    w ∈ validCodes r M ↔ ∃ e : LabelRow r (tick M), integerRow e=w := by
  classical
  exact ⟨fun u => (mem_filter.mp u).2,fun u => mem_filter.mpr ⟨mem_univ _,u⟩⟩

lemma code_bound (r M : ℕ) : #(validCodes r M) ≤ (r+2)^M := by
  have u := card_le_univ (validCodes r M)
  rwa [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at u

lemma Basket.expand {T : Type} [Fintype T] [DecidableEq T] (x : Basket T)
    (p : T → ℝ) : x.total p = ∑ i, (x.count i:ℝ)*p i := by
  rw [Basket.total,← sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=x.draw)
    (fun _ _ => mem_univ _) (fun j => p (x.draw j))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (g:=fun _ => p i) (fun j h => congrArg p (mem_filter.mp h).2),
    sum_const,nsmul_eq_mul]
  rfl

def GridLP (r : ℕ) (p : Fin M → ℝ) (v : ℝ) :=
  (∀ a, 0 ≤ p a ∧ p a ≤ v) ∧
    (∀ i j l : Fin M, i.val+j.val=l.val → p i+p j ≤ p l) ∧
    ∀ w ∈ validCodes r M, (r:ℝ)+1 ≤ ∑ i, ((w i).val:ℝ)*p i

lemma grid_lp_iff : GridPrice r p v ↔ GridLP r p v := by
  refine ⟨fun a => ⟨a.1,a.2.1,?_⟩,fun a => ⟨a.1,a.2.1,?_⟩⟩
  · intro w h
    obtain ⟨e,rfl⟩ := code_iff.mp h
    exact (a.2.2 e).trans_eq (Basket.expand e.demand p)
  intro e
  rw [Basket.expand]
  exact a.2.2 _ (code_iff.mpr ⟨e,rfl⟩)

theorem finite_program (h : 2 ≤ r) (z : 0 < M) :
    IsLeast {v | ∃ p : Fin M → ℝ, GridLP r p v} (gridMean r M) := by
  simp_rw [←grid_lp_iff]
  exact grid_minimum h z

end Frankl.FiniteThreshold
