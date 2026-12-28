module

public import Frankl.OrthogonalDet

/-!
# Positivity of the inverse for one negative face in every direction
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  {S T : Finset ι} {i j : ι}


def StrictRows (M : Matrix ι ι ℝ) :=
  (∀ i j, i ≠ j → M i j ≤ 0) ∧ ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ i, 0 < (M *ᵥ q) i

omit [DecidableEq ι] in
theorem order_inverse (s : StrictRows M) {x : ι → ℝ} (y : 0 ≤ M *ᵥ x) : 0 ≤ x := by
  intro i
  change 0 ≤ x i
  by_contra! k
  obtain ⟨h,q,p,g⟩ := s
  obtain ⟨j,_,m⟩ := exists_min_image univ (fun t => x t/q t) ⟨i,mem_univ i⟩
  let c := x j / q j
  have d : c < 0 := (m i (mem_univ i)).trans_lt (div_neg_of_neg_of_pos k (p i))
  have v : (M *ᵥ x) j ≤ c * (M *ᵥ q) j := by
    change (∑ i, M j i*x i) ≤ c*∑ i, M j i*q i
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [mul_left_comm c]
    by_cases e : j = t
    · subst t
      rw [show c*q j = x j from div_mul_cancel₀ _ (p j).ne']
    exact mul_le_mul_of_nonpos_left ((le_div_iff₀ (p t)).mp (m t ht)) (h _ _ e)
  exact (mul_neg_of_neg_of_pos d (g j)).not_ge ((y j).trans v)

theorem row_unit (s : StrictRows M) : IsUnit M := by
  refine mulVec_injective_iff_isUnit.mp ?_
  intro x y e
  have v : x ≤ y := sub_nonneg.mp (order_inverse s (x:=y-x)
    (by rw [mulVec_sub,e,sub_self]))
  exact le_antisymm v (sub_nonneg.mp (order_inverse s (x:=x-y) (by rw [mulVec_sub,e,sub_self])))

theorem dual_order (s : StrictRows M) {x : ι → ℝ} (y : 0 ≤ Mᵀ *ᵥ x) : 0 ≤ x := by
  intro j
  obtain ⟨v,k⟩ := (mulVec_surjective_iff_isUnit.mpr (row_unit s)) (Pi.single j 1)
  have z : 0 ≤ v := order_inverse s (by
    rw [k]
    intro i
    simp [Pi.single_apply]
    split <;> norm_num)
  have t := dotProduct_nonneg_of_nonneg z y
  rw [dotProduct_mulVec,vecMul_transpose,k,single_dotProduct,one_mul] at t
  exact t


lemma abs_cramer (s : StrictRows M) {y : ι → ℝ} (p : 0 ≤ y) :
    let z := Mᵀ.cramer y
    Mᵀ *ᵥ (fun i => |z i|) = |M.det| • y := by
  let z := Mᵀ.cramer y
  have u : Mᵀ *ᵥ z = M.det • y := by unfold z;rw [mulVec_cramer,det_transpose]
  change Mᵀ *ᵥ (fun i => |z i|) = |M.det| • y
  rcases le_total 0 M.det with h|h
  · have k : 0 ≤ z := dual_order s (by
      rw [u]
      exact fun i => mul_nonneg h (p i))
    have e : (fun i => |z i|) = z := funext fun i => abs_of_nonneg (k i)
    rw [e,abs_of_nonneg h,u]
  have k : 0 ≤ -z := dual_order s (by
    rw [mulVec_neg,u,← neg_smul]
    exact fun i => mul_nonneg (neg_nonneg.mpr h) (p i))
  have e : (fun i => |z i|) = -z := funext fun i =>
    abs_of_nonpos (neg_nonneg.mp (show 0 ≤ -z i from k i))
  rw [e,mulVec_neg,abs_of_nonpos h,u,neg_smul]

end Frankl.SmallExtension
