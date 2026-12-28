module

public import Frankl.ExitFlow

/-!
# Summing the edge charges and subtracting the bias

The face estimate is applied separately to every missing coordinate. We
extend by zero, exchange the three sums and then regroup by generators.
-/
@[expose] public section
noncomputable section
namespace Frankl.Classes
open Finset

variable {α : Type*} [DecidableEq α] {A : CubeFamily α} {B : α → CubeFamily α}
variable {V X y : Finset α} {j : α}

def Small (V : Finset α) (B : α → CubeFamily α) : Prop :=
  ∀ j ∈ V, B j ⊆ (V.erase j).powerset ∧ Rising (V.erase j) (B j) ∧
    3*#(B j) ≤ 2*2^#(V.erase j)

def missing (V : Finset α) (A : CubeFamily α) (B : α → CubeFamily α) (y : Finset α) : ℝ :=
  ∑ j ∈ V, if y ∈ B j then w A y else 0

theorem per_event (c : Closed A) (s : Small V B) (hj : j ∈ V) :
    (∑ y ∈ V.powerset, if y ∈ B j then w A y else 0) ≤
      ∑ i ∈ V, ∑ y ∈ V.powerset, (enter (B j) y i:ℝ) * w A (insert i y) := by
  obtain ⟨sub,rise,size⟩ := s j hj
  have a := StopProfile.entry sub rise size (w A) (fun y _ => nonneg A y)
    (fun y _ i _ => decreases c y i)
  have h : (V.erase j).powerset ⊆ V.powerset :=
    fun _ hy => mem_powerset.mpr ((mem_powerset.mp hy).trans (erase_subset ..))
  rw [sum_subset h (fun y _ hy => ite_eq_right (fun z => hy (sub z)) :
    ∀ y ∈ V.powerset, y ∉ (V.erase j).powerset → (if y ∈ B j then w A y else 0) = 0),
    sum_comm (s := (V.erase j).powerset)] at a
  have p (i : α) (y : Finset α) : 0 ≤ (enter (B j) y i:ℝ) * w A (insert i y) :=
    mul_nonneg (Nat.cast_nonneg _) (nonneg _ _)
  refine a.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset j V)
    fun i _ _ => sum_nonneg fun y _ => p i y))
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg h fun y _ _ => p i y

theorem all_events (c : Closed A) (s : Small V B) :
    ∑ y ∈ V.powerset, missing V A B y ≤ ∑ i ∈ V, ∑ y ∈ V.powerset, early V A B y i := by
  unfold missing early
  rw [sum_comm]
  refine (sum_le_sum fun _ hj => per_event c s hj).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma missing_eq (m : Matches V A B) (h : A ⊆ V.powerset)
    (x : X ∈ A) (g : y ∈ gens A X) :
    missing V A B y = (#(X \ y):ℝ) * w A y := by
  have sub : X \ y ⊆ V := sdiff_subset.trans (mem_powerset.mp (h x))
  rw [← count_mem sub]
  exact sum_congr rfl fun j hj => by simp only [m j hj X x y g]

theorem bias (m : Matches V A B) (h : A ⊆ V.powerset) :
    (∑ i ∈ V, ∑ y ∈ V.powerset, (w A y - w A (insert i y))) -
      2 * (∑ y ∈ V.powerset, missing V A B y) = ∑ X ∈ A, ((#V:ℝ) - 2*#X) := by
  rw [variation, mul_sum, ← sum_sub_distrib]
  refine (by_class h _ ?_).trans ?_
  · intro y u
    simp [missing,absent u]
  refine sum_congr rfl fun X x => ?_
  calc
    _ = ∑ y ∈ gens A X, ((#V:ℝ)-2*#X)*w A y := by
      refine sum_congr rfl fun y g => ?_
      have e : (#(X \ y):ℝ) + #y = #X := by
        exact_mod_cast card_sdiff_add_card_eq_card (mem_gens.mp g).1
      rw [missing_eq m h x g,← e]
      ring
    _ = _ := by rw [← mul_sum,mass x,mul_one]

theorem balance (c : Closed A) (m : Matches V A B) (s : Small V B) (h : A ⊆ V.powerset) :
    (∑ X ∈ A, ∑ i ∈ V, loss A X i) ≤ ∑ X ∈ A, ((#V:ℝ)-2*#X) := by
  rw [sum_comm,← bias m h]
  refine (sum_le_sum fun i _ => direction c m h i).trans ?_
  simp only [resid,sum_sub_distrib,← mul_sum]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (all_events c s) (by norm_num)) _

end Frankl.Classes
