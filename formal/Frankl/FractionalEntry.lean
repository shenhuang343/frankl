module

public import Frankl.ClassLines
public import Frankl.ThirdSharp
public import Frankl.ClassCriterion

/-!
# Rational entry rates for the omitted-coordinate events
-/

@[expose] public section
namespace Frankl.MinimumShadow
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {E : α → CubeFamily α} {u v : ℕ}

/-- A rational entry rate u/v on every face. -/
def Admits (V : Finset α) (E : α → CubeFamily α) (u v : ℕ) :=
  ∀ j ∈ V, E j ⊆ (V.erase j).powerset ∧ Rising (V.erase j) (E j) ∧
    ∀ k ≤ #(E j), u*k + v*(2*Frankl.F (2^#(V.erase j)-k)) ≤
      v*(#(V.erase j)*(2^#(V.erase j)-k))

theorem each_entry (c : Closed A) (s : Admits V E u v) (hj : j ∈ V) :
    (u:ℝ)*(∑ y ∈ V.powerset, if y ∈ E j then w A y else 0) ≤
      (v:ℝ)*∑ i ∈ V, ∑ y ∈ V.powerset, (enter (E j) y i:ℝ) * w A (insert i y) := by
  obtain ⟨sub,rise,size⟩ := s j hj
  have a := weighted_cut sub rise size (fun y => if y ∈ E j then w A y else 0)
    (fun y _ => by split <;> [exact Classes.nonneg _ _; exact le_rfl])
    (fun y _ h => by by_contra g; simp [g] at h)
  rw [incoming_weight (w A) (fun _ _ => Classes.nonneg _ _) (fun y _ i _ => decreases c y i)] at a
  have h : (V.erase j).powerset ⊆ V.powerset :=
    fun _ hy => mem_powerset.mpr ((mem_powerset.mp hy).trans (erase_subset ..))
  rw [sum_subset h (fun y _ hy => ite_eq_right (fun z => hy (sub z)) :
    ∀ y ∈ V.powerset, y ∉ (V.erase j).powerset → (if y ∈ E j then w A y else 0) = 0),
    sum_comm (s := (V.erase j).powerset)] at a
  have p (i : α) (y : Finset α) : 0 ≤ (enter (E j) y i:ℝ) * w A (insert i y) :=
    mul_nonneg (Nat.cast_nonneg _) (nonneg _ _)
  apply a.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset j V)
    fun i _ _ => sum_nonneg fun y _ => p i y)
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg h fun y _ _ => p i y

theorem total_entry (c : Closed A) (s : Admits V E u v) :
    (u:ℝ)*(∑ y ∈ V.powerset, missing V A E y) ≤ (v:ℝ)*∑ i ∈ V, ∑ y ∈ V.powerset, early V A E y i := by
  unfold missing early
  rw [sum_comm,mul_sum]
  refine (sum_le_sum fun _ hj => each_entry c s hj).trans_eq ?_
  rw [← mul_sum,sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm


noncomputable def cost (A : CubeFamily α) := ∑ X ∈ A, omissions #(gens A X)

lemma charge_control (m : Matches V A E) (a : A ⊆ V.powerset) :
    2 * (∑ y ∈ V.powerset, missing V A E y) ≤ cost A := by
  rw [by_class a _ (fun _ z => by simp [missing,absent z]),mul_sum]
  apply sum_le_sum
  intro X x
  have p : 0 < (#(gens A X):ℝ) := by exact_mod_cast gen_pos A X
  have t : (∑ y ∈ gens A X, (#(X \ y):ℝ)) ≤ Frankl.F #(gens A X) := by
    exact_mod_cast ClassAverage.holes A X
  rw [sum_congr (rfl : gens A X = _) (fun y h =>
      (missing_eq m a x h).trans (congrArg ((#(X \ y):ℝ) * ·) (value x h))),
      ← sum_mul,omissions]
  field_simp
  linarith only [t]

lemma transfer_bound (c : Closed A) (m : Matches V A E) (s : Admits V E u v)
    (a : A ⊆ V.powerset) (uv : u ≤ v) :
    (u-v:ℝ)*cost A ≤ v*∑ X ∈ A, ((#V:ℝ)-2*#X) := by
  have z (i : α) : 0 ≤ ∑ y ∈ V.powerset, resid V A E y i :=
    (sum_nonneg (fun _ _ => show (0:ℝ) ≤ loss A _ i by unfold loss;split <;> norm_num)).trans
      (direction c m a i)
  have g := sum_nonneg (s:=V) (fun i _ => z i)
  simp only [resid,sum_sub_distrib,← mul_sum] at g
  have f := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) v)
  have b := mul_le_mul_of_nonneg_left (charge_control m a)
    (sub_nonneg.mpr (show (u:ℝ) ≤ v by exact_mod_cast uv))
  rw [← Classes.bias m a]
  simp only [sum_sub_distrib]
  linarith only [total_entry c s,b,f]

noncomputable def surplus (V : Finset α) (B : CubeFamily α) :=
  2*AverageGap.mass B - (#V:ℝ)*#B

theorem lower_by_entry (p : B ⊆ V.powerset) (h : Stable A B)
    (s : Admits V (avoid V A B) u v) (uv : u ≤ v) :
    (u-v:ℝ)*cost (dual V B) ≤ v*surplus V B := by
  have t := transfer_bound (dual_closed V h.1) (records p h) s (dual_cube V B) uv
  have e : ∑ X ∈ dual V B, ((#V:ℝ)-2*#X) = surplus V B := by
    rw [dual,sum_image (dual_inj p)]
    unfold surplus AverageGap.mass
    rw [mul_sum,mul_comm (#V:ℝ),← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine sum_congr rfl fun X x => ?_
    have u : (#(V \ X):ℝ) + #X = #V := by
      exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp (p x))
    linarith only [u]
  rwa [e] at t


end Frankl.MinimumShadow
