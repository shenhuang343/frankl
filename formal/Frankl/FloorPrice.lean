module

public import Frankl.FloorCodes

/-!
# Extending floor grid prices to superadditive real prices
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r M : ℕ} {p : Fin M → ℝ} {v : ℝ} {z : 0 < M}

noncomputable def stepPrice (z : 0 < M) (p : Fin M → ℝ) (x : ℝ) :=
  if h : x ∈ Set.Ico (0:ℝ) 1 then p (lowerTick z ⟨x,h⟩) else 0

lemma price_tick (z : 0 < M) (p : Fin M → ℝ) {x : ℝ} (l : 0 ≤ x) (u : x < 1) :
    stepPrice z p x = p ⟨_,floor_ok z l u⟩ := by
  have t : x ∈ Set.Ico (0:ℝ) 1 := ⟨l,u⟩
  rw [stepPrice,dite_eq_left t]
  rfl

lemma FloorLP.pair (b : FloorLP r z p v) (i j l : Fin M) (e : i.val+j.val ≤ l.val) :
    p i+p j ≤ p l := by
  let k : Fin M := ⟨i.val+j.val,e.trans_lt l.isLt⟩
  let t : Fin M := ⟨l.val-k.val,(Nat.sub_le ..).trans_lt l.isLt⟩
  have g : k.val+t.val=l.val := Nat.add_sub_of_le e
  exact (b.2.1 _ _ k rfl).trans
    ((le_add_of_nonneg_right (b.1 t).1).trans (b.2.1 _ _ _ g))

lemma FloorLP.extend (b : FloorLP r z p v) :
    SuperPrice r cash (stepPrice z p) v := by
  refine ⟨fun x l u => by rw [price_tick z p l u];exact b.1 _,?_,?_⟩
  · intro x y l u d
    rw [price_tick z p l (by linarith),price_tick z p u (by linarith),
      price_tick z p (add_nonneg l u) d]
    apply b.pair
    dsimp only
    apply Nat.le_floor
    rw [Nat.cast_add,mul_add]
    exact add_le_add (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) l))
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) u))
  intro e
  have a := ((floor_lp_iff z).mp b).2.2 e
  refine a.trans_eq (sum_congr rfl fun i _ => ?_)
  exact (price_tick z p (e.demand.draw i).property.1 (e.demand.draw i).property.2).symm

theorem FloorLP.upper (b : FloorLP r z p v) (h : 2 ≤ r) : threshold r ≤ v :=
  (scalar_minimum h).2 ⟨_,b.extend⟩


end Frankl.FiniteThreshold
