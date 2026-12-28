module

public import Frankl.DirectionalBalance

/-!
# Transfer from individual faces to all stable tests
-/

@[expose] public section
namespace Frankl.SingleFace
open Finset LocalWeights StopEvents Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {E : α → CubeFamily α}

/-- Every increasing part of the avoidance event has enough weighted
incoming edges. -/
def FaceTest (V : Finset α) (P : CubeFamily α) (q : α → ℝ) : Prop :=
  ∀ j ∈ V, Pays (V.erase j) q (q j) (avoid V P ∅ j)

def StableTest (V : Finset α) (P : CubeFamily α) (q : α → ℝ) : Prop :=
  ∀ H ⊆ V.powerset, Stable P H → 0 ≤ score V q H

lemma restricted (f : FaceTest V P q) (H : CubeFamily α) (hj : j ∈ V) :
    Pays (V.erase j) q (q j) (avoid V P H j) := by
  have d : avoid V P H j ⊆ avoid V P ∅ j := by
    intro X x
    obtain ⟨s,v⟩ := mem_filter.mp x
    refine mem_filter.mpr ⟨s,?_⟩
    rintro ⟨Z,z,u,e⟩
    rw [union_empty] at z
    exact v ⟨Z,mem_union_left _ z,u,e⟩
  exact fun A a => f j hj A (a.trans d)

theorem each (c : Closed A) (p : ∀ i ∈ V, 0 ≤ q i) (a : E j ⊆ (V.erase j).powerset) (r : Rising (V.erase j) (E j))
    (t : Pays (V.erase j) q (q j) (E j)) :
    q j * (∑ y ∈ V.powerset, if y ∈ E j then w A y else 0) ≤
      ∑ i ∈ V, q i * ∑ y ∈ V.powerset, (enter (E j) y i:ℝ)*w A (insert i y) := by
  have s := SingleFace.entering (fun k h => p k (mem_of_mem_erase h)) a r t (w A)
    (fun y _ => nonneg A y) (fun y _ i _ => decreases c y i)
  have h : (V.erase j).powerset ⊆ V.powerset :=
    fun _ hy => mem_powerset.mpr ((mem_powerset.mp hy).trans (erase_subset ..))
  rw [sum_subset h (fun y _ hy => ite_eq_right (fun z => hy (a z)) :
    ∀ y ∈ V.powerset, y ∉ (V.erase j).powerset → (if y ∈ E j then w A y else 0) = 0)] at s
  have k (i : α) (y : Finset α) : 0 ≤ (enter (E j) y i:ℝ)*w A (insert i y) :=
    mul_nonneg (Nat.cast_nonneg _) (nonneg _ _)
  refine s.trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset j V)
    fun i u _ => mul_nonneg (p i u) (sum_nonneg fun y _ => k i y)))
  exact sum_le_sum fun i u => mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg h fun y _ _ => k i y) (p _ (mem_of_mem_erase u))

theorem total (c : Closed A) (p : ∀ i ∈ V, 0 ≤ q i)
    (t : ∀ j ∈ V, E j ⊆ (V.erase j).powerset ∧ Rising (V.erase j) (E j) ∧
      Pays (V.erase j) q (q j) (E j)) :
    (∑ j ∈ V, q j * ∑ y ∈ V.powerset, if y ∈ E j then w A y else 0) ≤
      ∑ i ∈ V, q i * ∑ y ∈ V.powerset, early V A E y i := by
  refine (sum_le_sum fun j hj => each c p (t j hj).1 (t j hj).2.1 (t j hj).2.2).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,sum_comm]
  rfl

theorem payment (c : Closed A) (m : Matches V A E) (a : A ⊆ V.powerset)
    (p : ∀ i ∈ V, 0 ≤ q i)
    (t : ∀ j ∈ V, E j ⊆ (V.erase j).powerset ∧ Rising (V.erase j) (E j) ∧
      Pays (V.erase j) q (q j) (E j)) :
    (∑ i ∈ V, q i * ∑ X ∈ A, loss A X i) ≤ -score V q A := by
  have d := total c p t
  have g (i : α) (hi : i ∈ V) :=
    mul_le_mul_of_nonneg_left (direction c m a i) (p i hi)
  have f (i : α) (hi : i ∈ V) := congrArg (q i * ·) (adjustment m a hi)
  have b := sum_congr (rfl : V = V) f
  have u := sum_le_sum g
  simp only [resid,sum_sub_distrib,← mul_sum,mul_sub,mul_neg,sum_neg_distrib,mul_left_comm (q _) (2:ℝ)] at u b
  unfold score
  linarith only [d,u,b]


/-- The weighted contribution of the points in the intersection of
all subrows is retained row by row. -/
theorem retained (p : ∀ i ∈ V, 0 ≤ q i) (f : FaceTest V P q)
    (h : H ⊆ V.powerset) (s : Stable P H) :
    (∑ i ∈ V, q i * ∑ X ∈ H, if i ∈ RankBoundary.forced H X then (1:ℝ) else 0)
      ≤ score V q H := by
  have d := payment (dual_closed V s.1) (records h s) (dual_cube _ _) p
    (fun j hj => ⟨filter_subset ..,rising _ _ _ _,restricted f _ hj⟩)
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => congrArg (q i * ·) ?_)) (d.trans_eq ?_)
  · rw [dual,sum_image (dual_inj h)]
    exact sum_congr rfl fun X x => (StopRanks.lost h x hi).symm
  unfold score
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i hi => by rw [dual_mark h hi,mul_neg,neg_neg]

theorem sufficient (p : ∀ i ∈ V, 0 ≤ q i) (f : FaceTest V P q) :
    StableTest V P q :=
  fun _ h s => (sum_nonneg fun i hi => mul_nonneg (p i hi)
    (sum_nonneg fun _ _ => by split <;> norm_num)).trans (retained p f h s)

end Frankl.SingleFace
