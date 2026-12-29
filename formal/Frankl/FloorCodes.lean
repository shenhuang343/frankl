module

public import Frankl.FinitePrices

/-!
# Coding the row constraints for an upper grid program
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r M : ℕ} {p : Fin M → ℝ} {v : ℝ}

lemma floor_ok (z : 0 < M) {x : ℝ} (l : 0 ≤ x) (u : x < 1) : ⌊(M:ℝ)*x⌋₊ < M := by
  have h : (0:ℝ) < M := by exact_mod_cast z
  exact (Nat.floor_lt (mul_nonneg h.le l)).mpr (by simpa using mul_lt_mul_of_pos_left u h)

noncomputable def lowerTick (z : 0 < M) (x : UnitShare) : Fin M :=
  ⟨⌊(M:ℝ)*cash x⌋₊,floor_ok z x.property.1 x.property.2⟩

noncomputable def pricedBasket (z : 0 < M) (e : LabelRow r cash) : Basket (Fin M) where
  slots := e.demand.slots
  draw := lowerTick z ∘ e.demand.draw

lemma floor_bound (z : 0 < M) (e : LabelRow r cash) (i : Fin M) :
    (pricedBasket z e).count i < r+2 := by
  have b : (pricedBasket z e).count i ≤ Fintype.card (pricedBasket z e).slots := card_le_univ _
  have t := card_le_univ e.live
  change (pricedBasket z e).count i ≤ Fintype.card (↥e.live) at b
  rw [Fintype.card_coe] at b
  rw [e.size] at t
  omega

noncomputable def floorCode (z : 0 < M) (e : LabelRow r cash) (i : Fin M) : Fin (r+2) :=
  ⟨(pricedBasket z e).count i,floor_bound z e i⟩

open scoped Classical in
noncomputable def floorCodes (r : ℕ) (z : 0 < M) : Finset (Fin M → Fin (r+2)) :=
  univ.filter fun w => ∃ e : LabelRow r cash, floorCode z e=w

lemma floor_code_iff (z : 0 < M) {w : Fin M → Fin (r+2)} :
    w ∈ floorCodes r z ↔ ∃ e : LabelRow r cash, floorCode z e=w := by
  classical
  exact ⟨fun u => (mem_filter.mp u).2,fun u => mem_filter.mpr ⟨mem_univ _,u⟩⟩

def FloorLP (r : ℕ) (z : 0 < M) (p : Fin M → ℝ) (v : ℝ) :=
  (∀ a, 0 ≤ p a ∧ p a ≤ v) ∧
    (∀ i j l : Fin M, i.val+j.val=l.val → p i+p j ≤ p l) ∧
    ∀ w ∈ floorCodes r z, (r:ℝ)+1 ≤ ∑ i, ((w i).val:ℝ)*p i

lemma floor_lp_iff (z : 0 < M) :
    FloorLP r z p v ↔ (∀ a, 0 ≤ p a ∧ p a ≤ v) ∧
      (∀ i j l : Fin M, i.val+j.val=l.val → p i+p j ≤ p l) ∧
      ∀ e : LabelRow r cash, (r:ℝ)+1 ≤ (pricedBasket z e).total p := by
  refine ⟨fun a => ⟨a.1,a.2.1,?_⟩,fun a => ⟨a.1,a.2.1,?_⟩⟩
  · intro e
    rw [Basket.expand]
    exact a.2.2 _ ((floor_code_iff z).mpr ⟨e,rfl⟩)
  intro w t
  obtain ⟨e,rfl⟩ := (floor_code_iff z).mp t
  exact (a.2.2 e).trans_eq (Basket.expand _ p)


end Frankl.FiniteThreshold
