module

public import Frankl.CubeSigns
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# An elementary determinant bound by orthogonalizing rows
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  {S T : Finset ι} {i j : ι}


def Ortho (M : Matrix ι ι ℝ) (S : Finset ι) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → M i ⬝ᵥ M j = 0

omit [DecidableEq ι] in
lemma project (x y : ι → ℝ) :
    ∃ c : ℝ, (x+c • y) ⬝ᵥ y = 0 ∧
      (x+c • y) ⬝ᵥ (x+c • y) ≤ x ⬝ᵥ x := by
  by_cases h : y ⬝ᵥ y = 0
  · rw [dotProduct_self_eq_zero.mp h]
    exact ⟨0,by simp⟩
  let c := -(x ⬝ᵥ y)/(y ⬝ᵥ y)
  have k : (x+c • y) ⬝ᵥ y = 0 := by
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,show c*(y ⬝ᵥ y) = -(x ⬝ᵥ y)
      from div_mul_cancel₀ _ h,add_neg_cancel]
  refine ⟨c,k,?_⟩
  have d : 0 ≤ y ⬝ᵥ y := sum_nonneg fun i _ => mul_self_nonneg _
  rw [dotProduct_add,dotProduct_smul,k,smul_zero,add_zero,
    add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm y x]
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul] at k
  linarith only [congrArg (c*·) k, mul_nonneg (sq_nonneg c) d]

lemma perpendicular (a : Ortho M S) (o : i ∉ S) (s : T ⊆ S) :
    ∃ N : Matrix ι ι ℝ, N.det = M.det ∧ (∀ j, j ≠ i → N j = M j) ∧
      N i ⬝ᵥ N i ≤ M i ⬝ᵥ M i ∧ ∀ j ∈ T, N i ⬝ᵥ M j = 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨M,rfl,fun _ _ => rfl,le_rfl,by simp⟩
  | @insert j T t ih =>
    obtain ⟨N,h,e,b,g⟩ := ih ((subset_insert ..).trans s)
    have x := s (mem_insert_self ..)
    have u : j ≠ i := fun d => o (d ▸ x)
    obtain ⟨c,k,r⟩ := project (N i) (N j)
    refine ⟨N.updateRow i (N i+c • N j), (N.det_updateRow_add_smul_self u.symm c).trans h,
      fun l z => (updateRow_ne z).trans (e _ z),by rw [updateRow_self];exact r.trans b,?_⟩
    intro l hl
    rw [updateRow_self]
    rcases mem_insert.mp hl with rfl|y
    · rwa [← e l u]
    have z := a _ x _ (s (mem_insert_of_mem y)) (fun v => t (v ▸ y))
    rw [add_dotProduct,smul_dotProduct,e _ u,z,smul_zero,add_zero,g _ y]


lemma orthogonalize (M : Matrix ι ι ℝ) (S : Finset ι) :
    ∃ N : Matrix ι ι ℝ, N.det = M.det ∧ Ortho N S ∧ ∀ i, N i ⬝ᵥ N i ≤ M i ⬝ᵥ M i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨M,rfl,by simp [Ortho],fun _ => le_rfl⟩
  | @insert i S o ih =>
    obtain ⟨N,d,h,r⟩ := ih
    obtain ⟨A,a,e,b,g⟩ := perpendicular h o Subset.rfl
    refine ⟨A,a.trans d,?_,?_⟩
    · intro k hk j hj t
      have n : ∀ l ∈ S, l ≠ i := fun l hl z => o (z ▸ hl)
      rcases mem_insert.mp hk with rfl|x
      · have y := (mem_insert.mp hj).resolve_left t.symm
        rw [e _ (n _ y),g _ y]
      rcases mem_insert.mp hj with rfl|y
      · rw [dotProduct_comm,e _ (n _ x),g _ x]
      rw [e _ (n _ x),e _ (n _ y),h k x j y t]
    intro j
    by_cases t : j = i
    · subst j
      exact b.trans (r _)
    rw [e j t]
    exact r j

lemma ortho_det (a : Ortho M univ) : M.det^2 = ∏ i, (M i ⬝ᵥ M i) := by
  have e : M * Mᵀ = diagonal fun i => M i ⬝ᵥ M i := by
    ext i j
    change M i ⬝ᵥ M j = _
    by_cases x : i = j
    · subst j
      rw [diagonal_apply_eq]
    rw [diagonal_apply_ne _ x,a _ (mem_univ i) _ (mem_univ j) x]
  rw [pow_two]
  simpa [det_mul,det_transpose,det_diagonal] using congrArg det e

theorem square_det_bound (M : Matrix ι ι ℝ) {B : ℝ} (p : 0 ≤ B)
    (h : ∀ i, M i ⬝ᵥ M i ≤ B^2) : |M.det| ≤ B ^ Fintype.card ι := by
  obtain ⟨N,d,a,g⟩ := orthogonalize M univ
  have v : M.det^2 ≤ (B^Fintype.card ι)^2 := by
    rw [← d,ortho_det a,← pow_mul,mul_comm, pow_mul,← card_univ,← prod_const]
    exact prod_le_prod₀ (f:=fun i => N i ⬝ᵥ N i) (fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)
      (fun i _ => (g i).trans (h i))
  exact abs_le_of_sq_le_sq v (by positivity)

end Frankl.SmallExtension
