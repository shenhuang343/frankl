module

public import Frankl.FaceExtensions

/-!
# Strict payment when the entire avoidance event has surplus
-/

@[expose] public section
namespace Frankl.EqualFaces
open Finset LocalWeights StopEvents Classes SingleFace

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {t : ℝ} {E : α → CubeFamily α}

lemma incoming_strict (p : ∀ j ∈ S, 0 ≤ q j) (hs : B ⊆ S.powerset)
    (hb : Rising S B) (test : SingleFace.Pays S q t B) (extra : t*#B < cost S q B)
    (f : Finset α → ℝ) (lo : ∀ x ∈ S.powerset, 0 < f x)
    (dec : ∀ x ∈ S.powerset, ∀ j ∈ S, f (insert j x) ≤ f x) :
    t*(∑ x ∈ S.powerset, if x ∈ B then f x else 0) <
    ∑ i ∈ S, q i * ∑ x ∈ S.powerset, (enter B x i:ℝ) * f (insert i x) := by
  obtain ⟨z,m,d⟩ := exists_min_image S.powerset f ⟨S,mem_powerset.mpr Subset.rfl⟩
  have h := SingleFace.entering p hs hb test (fun y => f y - f z)
    (fun x hx => sub_nonneg.mpr (d x hx))
    (fun x hx j hj => sub_le_sub (dec x hx j hj) le_rfl)
  have a : (S.powerset.filter (· ∈ B)) = B := by
    ext X
    exact mem_filter.trans ⟨And.right, fun x => ⟨hs x,x⟩⟩
  rw [← sum_filter,a,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul] at h
  simp_rw [mul_sub,sum_sub_distrib] at h
  rw [← sum_filter,a]
  have g := mul_lt_mul_of_pos_right extra (lo z m)
  rw [cost,sum_mul] at g
  simp_rw [mul_assoc] at g
  linarith only [g,h]

theorem each_strict (c : Closed A) (top : V ∈ A)
    (p : ∀ i ∈ V, 0 ≤ q i) (a : E j ⊆ (V.erase j).powerset) (r : Rising (V.erase j) (E j))
    (t : SingleFace.Pays (V.erase j) q (q j) (E j))
    (strict : q j * #(E j) < cost (V.erase j) q (E j)) :
    q j * (∑ y ∈ V.powerset, if y ∈ E j then w A y else 0) <
      ∑ i ∈ V, q i * ∑ y ∈ V.powerset, (enter (E j) y i:ℝ)*w A (insert i y) := by
  have pos (y) (hy : y ∈ (V.erase j).powerset) : 0 < w A y := by
    obtain ⟨X,x,m⟩ := c.gen_exists ⟨V,top,(mem_powerset.mp hy).trans (erase_subset ..)⟩
    rw [value x m]
    exact one_div_pos.mpr (by exact_mod_cast gen_pos A X)
  have s := incoming_strict (fun k h => p k (mem_of_mem_erase h)) a r t strict (w A)
    pos (fun y _ i _ => decreases c y i)
  have h : (V.erase j).powerset ⊆ V.powerset :=
    fun _ hy => mem_powerset.mpr ((mem_powerset.mp hy).trans (erase_subset ..))
  rw [sum_subset h (fun y _ hy => ite_eq_right (fun z => hy (a z)) :
    ∀ y ∈ V.powerset, y ∉ (V.erase j).powerset → (if y ∈ E j then w A y else 0) = 0)] at s
  have k (i : α) (y : Finset α) : 0 ≤ (enter (E j) y i:ℝ)*w A (insert i y) :=
    mul_nonneg (Nat.cast_nonneg _) (nonneg _ _)
  refine s.trans_le (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset j V)
    fun i u _ => mul_nonneg (p i u) (sum_nonneg fun y _ => k i y)))
  exact sum_le_sum fun i u => mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg h fun y _ _ => k i y) (p _ (mem_of_mem_erase u))

theorem total_strict (c : Closed A) (top : V ∈ A) (p : ∀ i ∈ V, 0 ≤ q i)
    (t : ∀ j ∈ V, E j ⊆ (V.erase j).powerset ∧ Rising (V.erase j) (E j) ∧
      SingleFace.Pays (V.erase j) q (q j) (E j))
    (hj : j ∈ V) (strict : q j * #(E j) < cost (V.erase j) q (E j)) :
    (∑ j ∈ V, q j * ∑ y ∈ V.powerset, if y ∈ E j then w A y else 0) <
      ∑ i ∈ V, q i * ∑ y ∈ V.powerset, early V A E y i := by
  have l (i) (hi : i ∈ V) := SingleFace.each c p (t i hi).1 (t i hi).2.1 (t i hi).2.2
  have r := each_strict c top p (t j hj).1 (t j hj).2.1 (t j hj).2.2 strict
  refine lt_of_lt_of_eq (sum_lt_sum l ⟨j,hj,r⟩) ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,sum_comm]
  rfl

theorem payment_strict (c : Closed A) (top : V ∈ A) (m : Matches V A E) (a : A ⊆ V.powerset)
    (p : ∀ i ∈ V, 0 ≤ q i)
    (t : ∀ j ∈ V, E j ⊆ (V.erase j).powerset ∧ Rising (V.erase j) (E j) ∧
      SingleFace.Pays (V.erase j) q (q j) (E j))
    (hj : j ∈ V) (strict : q j * #(E j) < cost (V.erase j) q (E j)) :
    (∑ i ∈ V, q i * ∑ X ∈ A, loss A X i) < -score V q A := by
  have d := total_strict c top p t hj strict
  have g (i : α) (hi : i ∈ V) :=
    mul_le_mul_of_nonneg_left (direction c m a i) (p i hi)
  have f (i : α) (hi : i ∈ V) := congrArg (q i * ·) (adjustment m a hi)
  have b := sum_congr (rfl : V = V) f
  have u := sum_le_sum g
  simp only [resid,sum_sub_distrib,← mul_sum,mul_sub,mul_neg,sum_neg_distrib,mul_left_comm (q _) (2:ℝ)] at u b
  unfold score
  linarith only [d,u,b]


/-- A stable test of score zero containing the empty row saturates
every one of its full avoidance events. -/
theorem saturated (p : ∀ i ∈ V, 0 ≤ q i) (f : FaceTest V P q)
    (h : H ⊆ V.powerset) (s : Stable P H) (e : ∅ ∈ H)
    (zero : score V q H ≤ 0) (hj : j ∈ V) :
    cost (V.erase j) q (avoid V P H j) ≤ q j * #(avoid V P H j) := by
  by_contra! big
  have top : V ∈ dual V H :=
    mem_image.mpr ⟨∅,e,sdiff_empty⟩
  have g := payment_strict (dual_closed V s.1) top (records h s) (dual_cube ..) p
    (fun i hi => ⟨filter_subset ..,rising _ _ _ _,restricted f _ hi⟩) hj big
  have a : 0 ≤ ∑ i ∈ V, q i * ∑ X ∈ dual V H, loss (dual V H) X i :=
    sum_nonneg fun i hi => mul_nonneg (p _ hi) (sum_nonneg fun _ _ => by
      unfold loss
      split <;> norm_num)
  have z : -score V q (dual V H) = score V q H := by
    rw [score,score,← sum_neg_distrib]
    exact sum_congr rfl fun i hi => by rw [dual_mark h hi,mul_neg,neg_neg]
  linarith only [g,a,z,zero]

end Frankl.EqualFaces
