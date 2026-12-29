module

public import Frankl.FloorPrice

/-!
# A nonzero floor label at a minimum weight makes the upper LP feasible
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r M : ℕ} {p : Fin M → ℝ} {v : ℝ} {z : 0 < M}

lemma LabelRow.one_high (e : LabelRow r cash) (g : den r ≤ M) :
    ∃ i ∈ e.live, (1:ℝ) ≤ M*cash (e.label i) := by
  obtain ⟨i,u,m⟩ := exists_min_image e.live e.w e.live_nonempty
  obtain ⟨j,t⟩ := (e.choice i).1
  have b := card_le_card (e.choice i).2
  rw [card_erase_of_mem u] at b
  have l := card_le_univ e.live
  rw [e.size] at l
  have a := (den_mono (s:=#(e.menu i)) (r:=r) (by omega)).trans g
  have w := price_nonneg (fun j => (e.pos j).le) (e.menu i)
  have v : e.w i ≤ (M:ℝ)*FactorCosts.price e.w (e.menu i) := by
    refine (m j (mem_of_mem_erase ((e.choice i).2 t))).trans ?_
    refine (single_le_sum (f:=e.w) (fun k _ => (e.pos k).le) t).trans ?_
    rw [← value _ (e.choice i).1]
    exact mul_le_mul_of_nonneg_right a w
  refine ⟨i,u,le_trans ?_ (mul_le_mul_of_nonneg_left (e.paid i u) (Nat.cast_nonneg M))⟩
  rwa [← mul_div_assoc,one_le_div (e.pos i)]

noncomputable def linearStep (r : ℕ) (i : Fin M) : ℝ := i.val*((r:ℝ)+1)

theorem floor_feasible (z : 0 < M) (g : den r ≤ M) :
    FloorLP r z (linearStep r) ((M:ℝ)*((r:ℝ)+1)) := by
  apply (floor_lp_iff z).mpr
  have n (i : Fin M) : 0 ≤ linearStep r i := by unfold linearStep;positivity
  refine ⟨fun i => ⟨n i,mul_le_mul_of_nonneg_right
    (by exact_mod_cast i.isLt.le) (by positivity)⟩,?_,?_⟩
  · intro i j l e
    rw [linearStep,linearStep,linearStep,← add_mul,← Nat.cast_add,e]
  intro e
  obtain ⟨i,b,u⟩ := e.one_high g
  have t : 1 ≤ (lowerTick z (e.label i)).val := Nat.le_floor (by rwa [Nat.cast_one])
  let a : (pricedBasket z e).slots := (⟨i,b⟩ : ↥e.live)
  refine le_trans ?_ (single_le_sum (f:=fun j => linearStep r ((pricedBasket z e).draw j))
    (fun _ _ => n _) (mem_univ a))
  exact le_mul_of_one_le_left (by positivity)
    (show (1:ℝ) ≤ (lowerTick z (e.label i)).val by exact_mod_cast t)


end Frankl.FiniteThreshold
