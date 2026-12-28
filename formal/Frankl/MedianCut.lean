module

public import Frankl.CutIntegral

/-!
# Extending the cut inequality across a median
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {M : α → α → ℝ} {f : α → ℝ} {b d : ℝ}

omit [DecidableEq α] in
lemma median_exists (v : V.Nonempty) (f : α → ℝ) :
    ∃ t : ℝ, 2*#(V.filter fun i => t < f i) ≤ #V ∧
      2*#(V.filter fun i => f i < t) ≤ #V := by
  let B := V.filter fun i => #V ≤ 2*#(V.filter fun j => f j ≤ f i)
  obtain ⟨x,hx,u⟩ := exists_max_image V f v
  have a : x ∈ B := by
    refine mem_filter.mpr ⟨hx,?_⟩
    rw [filter_true_of_mem u]
    omega
  obtain ⟨y,hy,g⟩ := exists_min_image B f ⟨x,a⟩
  refine ⟨f y,?_,?_⟩
  · have k := (mem_filter.mp hy).2
    have e := card_filter_add_card_filter_not (s:=V) (fun i => f i ≤ f y)
    simp only [not_le] at e
    omega
  by_contra! h
  have e : (V.filter fun i => f i < f y).Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,m⟩ := exists_max_image _ f e
  have l := card_le_card (show (V.filter fun j => f j < f y) ⊆
      V.filter fun j => f j ≤ f i from fun j t => mem_filter.mpr ⟨(mem_filter.mp t).1,m j t⟩)
  have j : i ∈ B := mem_filter.mpr ⟨(mem_filter.mp hi).1,by omega⟩
  exact (g i j).not_gt (mem_filter.mp hi).2

lemma median_term (x y t : ℝ) :
    (max (x-t) 0-max (y-t) 0)^2+(max (t-x) 0-max (t-y) 0)^2 ≤ (x-y)^2 := by
  rcases le_total x t with a|a <;> rcases le_total y t with c|c
  · rw [max_eq_right (sub_nonpos.mpr a),max_eq_right (sub_nonpos.mpr c),
      max_eq_left (sub_nonneg.mpr a),max_eq_left (sub_nonneg.mpr c)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr a),max_eq_left (sub_nonneg.mpr c),
      max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr c)]
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]
  · rw [max_eq_left (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr c),
      max_eq_right (sub_nonpos.mpr a),max_eq_left (sub_nonneg.mpr c)]
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]
  rw [max_eq_left (sub_nonneg.mpr a),max_eq_left (sub_nonneg.mpr c),
    max_eq_right (sub_nonpos.mpr a),max_eq_right (sub_nonpos.mpr c)]
  exact le_of_eq (by ring)

lemma median_gap (v : V.Nonempty) (p : SelfAdjointOn V M)
    (m : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ M i j)
    (w : ∀ i ∈ V, ∑ j ∈ V, M i j ≤ d) (g : 0 < d) (r : 0 ≤ b)
    (z : BoundCuts V M b) (f : α → ℝ) :
    ∃ t : ℝ, b^2*squares (fun i => f i-t) V ≤ d*dirichlet V M f := by
  obtain ⟨t,l,h⟩ := median_exists v f
  let a (i : α) := max (f i-t) 0
  let c (i : α) := max (t-f i) 0
  have u : 2*#(V.filter fun i => a i ≠ 0) ≤ #V := by
    refine le_trans (b:=2*#(V.filter fun i => t < f i)) (Nat.mul_le_mul_left _ (card_le_card ?_)) l
    intro i y
    obtain ⟨u',v'⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨u',lt_of_not_ge (fun e => v' (max_eq_right (sub_nonpos.mpr e)))⟩
  have j : 2*#(V.filter fun i => c i ≠ 0) ≤ #V := by
    refine le_trans (b:=2*#(V.filter fun i => f i < t)) (Nat.mul_le_mul_left _ (card_le_card ?_)) h
    intro i y
    obtain ⟨u',v'⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨u',lt_of_not_ge (fun e => v' (max_eq_right (sub_nonpos.mpr e)))⟩
  have e : squares (fun i => f i-t) V = squares a V + squares c V := by
    rw [squares,squares,squares,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold a c
    rcases le_total (f i) t with x|x
    · rw [max_eq_right (sub_nonpos.mpr x),max_eq_left (sub_nonneg.mpr x)]
      ring
    rw [max_eq_left (sub_nonneg.mpr x),max_eq_right (sub_nonpos.mpr x)]
    ring
  have t' : dirichlet V M a + dirichlet V M c ≤ dirichlet V M f := by
    simp only [dirichlet,← sum_add_distrib,← mul_add]
    exact sum_le_sum fun i hi => sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (median_term (f i) (f k) t) (m i hi k hk)
  refine ⟨t,?_⟩
  rw [e,mul_add]
  refine (add_le_add (support_gap p m w g r z u) (support_gap p m w g r z j)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left t' g.le


end Frankl.DegreeBound
