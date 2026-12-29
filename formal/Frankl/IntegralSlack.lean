module

public import Frankl.ExactAverage
public import Frankl.ParityDivisor
public import Frankl.SpectralError

/-!
# A uniform margin somewhere in a finite rational comparison
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels Matrix SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  {b : ι → ℝ} {q c : ℝ}

lemma dominant_norm (y : ι → ℝ) (i : ι) (v : y i ≤ 1)
    (p : 0 < ∑ j, y j) (f : ∀ j, i ≠ j → y j ≤ 0) :
    ∑ j, y j * y j ≤ 2 := by
  have m : ∑ j ∈ univ.erase i, -y j < y i := by
    rw [← add_sum_erase univ y (mem_univ i)] at p
    rw [sum_neg_distrib]
    linarith only [p]
  have d (j : ι) (a : j ∈ univ.erase i) : 0 ≤ -y j :=
    neg_nonneg.mpr (f j (mem_erase.mp a).1.symm)
  have t : 0 < y i := lt_of_le_of_lt (sum_nonneg d) m
  rw [← add_sum_erase _ _ (mem_univ i)]
  have r : ∑ j ∈ univ.erase i, y j*y j ≤ ∑ j ∈ univ.erase i, -y j := by
    refine sum_le_sum fun j a => ?_
    have g := (single_le_sum d a).trans (m.le.trans v)
    nlinarith only [d j a,g]
  nlinarith only [r,t,m,v]

lemma replace_bound (k : ι) (w : ι → ℝ)
    (g : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (u : ∀ i, ∑ j, M i j * M i j ≤ 2) :
    |(M.updateCol k w).det| ≤ 2^Fintype.card ι := by
  apply square_det_bound _ (by norm_num)
  intro i
  rw [dotProduct,← add_sum_erase _ _ (mem_univ k),updateCol_self]
  have e : ∑ j ∈ univ.erase k, M.updateCol k w i j * M.updateCol k w i j ≤ 2 := by
    refine le_trans ?_ (u i)
    rw [← add_sum_erase _ (fun j => M i j*M i j) (mem_univ k)]
    refine le_trans (le_of_eq (sum_congr rfl ?_))
      (le_add_of_nonneg_left (mul_self_nonneg _))
    intro j hj
    rw [updateCol_ne (mem_erase.mp hj).1]
  nlinarith only [e,(g i).1,(g i).2]

lemma some_waste (k : ι) (v : ∀ i, M i i ≤ 1)
    (p : ∀ i, 0 < ∑ j, M i j) (f : ∀ i j, i ≠ j → M i j ≤ 0)
    (a : 0 < q) (h : 1 ≤ q^Fintype.card ι*|M.det|) :
    ∃ i, 1 ≤ (3*q)^Fintype.card ι*∑ j, M i j := by
  let r := Fintype.card ι
  let w := fun i => (3*q)^r*∑ j, M i j
  by_contra! z
  have u := replace_bound (M:=M) k w
    (fun i => ⟨mul_nonneg (by positivity) (p i).le,(z i).le⟩)
    (fun i => dominant_norm (M i) i (v i) (p i) (f i))
  have d : (M.updateCol k w).det = (3*q)^r*M.det := by
    have e := det_updateCol_sum M k (fun _ => (3*q)^r)
    simpa only [w,smul_eq_mul,mul_sum] using e
  rw [d,abs_mul,abs_of_pos (by positivity : 0 < (3*q)^r),mul_pow,mul_assoc] at u
  have m : 0 < r := Fintype.card_pos_iff.mpr ⟨k⟩
  have t : (2:ℝ)^r < 3^r := pow_lt_pow_left₀ (by norm_num) (by norm_num) m.ne'
  exact (t.trans_le (le_mul_of_one_le_right (by positivity) h)).not_ge u



lemma det_lower (a : 0 < q)
    (n : ∀ i j, ∃ z : ℤ, q*M i j = z) (s : StrictRows M) :
    1 ≤ q^Fintype.card ι*|M.det| := by
  obtain ⟨l,t⟩ := det_integer (M:=q • M) fun i j => n i j
  rw [det_smul,abs_mul,abs_of_pos (pow_pos a _)] at t
  have p : 0 < |M.det| :=
    abs_pos.mpr (M.isUnit_iff_isUnit_det.mp (row_unit s)).ne_zero
  have z : (0:ℝ) < l := by rw [← t];positivity
  rw [t]
  exact_mod_cast (show 1 ≤ l by exact_mod_cast z)

theorem row_waste (k : ι) (v : ∀ i, M i i ≤ 1)
    (f : ∀ i j, i ≠ j → M i j ≤ 0)
    (p : ∀ i, 0 < b i) (g : ∀ i, 0 < (M *ᵥ b) i)
    (a : 0 < q) (n : ∀ i j, ∃ z : ℤ, q*M i j = z) :
    ∃ i, b i ≤ (3*q)^Fintype.card ι*(M *ᵥ b) i := by
  let N := diagonal (fun i => (b i)⁻¹) * M * diagonal b
  have d : N.det = M.det := by
    have t : (∏ i, b i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (p i).ne'
    rw [show N= _ from rfl,det_mul,det_mul,det_diagonal,det_diagonal,prod_inv_distrib]
    field_simp
  have e (i : ι) : (∑ j, N i j) = (M *ᵥ b) i / b i := by
    simp only [N,mul_diagonal,diagonal_mul,mul_assoc,← mul_sum,div_eq_inv_mul]
    rfl
  obtain ⟨i,t⟩ := some_waste (M:=N) (q:=q) k
    (by
      intro i
      dsimp only [N]
      rw [mul_diagonal,diagonal_mul,mul_comm _ (b i),← mul_assoc,mul_inv_cancel₀ (p i).ne',
        one_mul]
      exact v i)
    (fun i => by rw [e];exact div_pos (g i) (p i))
    (fun i j u => by
      dsimp only [N]
      rw [mul_diagonal,diagonal_mul]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (p i).le) (f i j u)) (p j).le)
    a (by rw [d];exact det_lower a n ⟨f,b,p,g⟩)
  rw [e,← mul_div_assoc,le_div_iff₀ (p i),one_mul] at t
  exact ⟨i,t⟩



variable {A₀ : α → α → ℝ} {y : α → ℝ} {s : ℕ}

theorem relative_waste (z : S.Nonempty) (h : #S ≤ s) (l : S ⊆ V)
    (a : 1 ≤ q) (iQ : ∃ t : ℤ, q = t)
    (n : ∀ i ∈ V, ∀ j ∈ V, ∃ t : ℤ, q*A₀ i j = t)
    (w : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ A₀ i j)
    (v : ∀ i ∈ V, 0 < y i) (r : ∀ i ∈ V, applyTo V A₀ y i < y i)
    (f : ∀ i ∈ S, ∀ j ∈ V, 0 < A₀ i j → j ∈ S) :
    ∃ i ∈ S, y i ≤ (3*q)^s * (y i-applyTo V A₀ y i) := by
  obtain ⟨k,hk⟩ := z
  let M : Matrix ↥S ↥S ℝ := 1 - Matrix.of (fun i j => A₀ i.val j.val)
  let b := fun i : ↥S => y i.val
  have e (i : ↥S) : (M *ᵥ b) i = y i.val - applyTo V A₀ y i.val := by
    dsimp only [M]
    rw [sub_mulVec,one_mulVec,Pi.sub_apply]
    change y i.val - (∑ j : ↥S, A₀ i.val j.val * y j.val) = _
    congr 1
    refine (sum_attach S (fun j => A₀ i.val j*y j)).trans ?_
    apply sum_subset l
    intro j hj x
    have d := le_antisymm (le_of_not_gt (fun p => x (f i.val i.property j hj p)))
      (w i.val (l i.property) j hj)
    rw [d,zero_mul]
  have p (i : ↥S) : 0 < b i := v _ (l i.property)
  have g (i : ↥S) : 0 < (M *ᵥ b) i := by
    rw [e]
    exact sub_pos.mpr (r _ (l i.property))
  obtain ⟨t,ht⟩ := iQ
  have u (i j : ↥S) : ∃ z : ℤ, q*M i j = z := by
    obtain ⟨m,e'⟩ := n _ (l i.property) _ (l j.property)
    simp only [M,Matrix.sub_apply,Matrix.one_apply,of_apply,mul_sub,e']
    split
    · exact ⟨t-m,by rw [mul_one,ht,Int.cast_sub]⟩
    exact ⟨-m,by simp⟩
  obtain ⟨i,b'⟩ := row_waste (M:=M) (q:=q) ⟨k,hk⟩ (fun i => by
    simp [M,w _ (l i.property) _ (l i.property)])
    (fun i j h => by simp [M,h,w _ (l i.property) _ (l j.property)])
    p g (lt_of_lt_of_le zero_lt_one a) u
  have d := g i
  rw [e,Fintype.card_coe] at b'
  rw [e] at d
  exact ⟨_,i.property,b'.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) h) d.le)⟩

theorem closed_waste (z : S.Nonempty) (h : #S ≤ s) (l : S ⊆ V)
    (a : 1 ≤ q) (iQ : ∃ t : ℤ, q = t)
    (n : ∀ i ∈ V, ∀ j ∈ V, ∃ t : ℤ, q*A₀ i j = t)
    (w : ∀ i ∈ V, ∀ j ∈ V, 0 ≤ A₀ i j)
    (v : ∀ i ∈ V, 1 ≤ y i) (r : ∀ i ∈ V, applyTo V A₀ y i < y i)
    (f : ∀ i ∈ S, ∀ j ∈ V, 0 < A₀ i j → j ∈ S) :
    ∃ i ∈ S, 1 ≤ (3*q)^s * (y i-applyTo V A₀ y i) := by
  obtain ⟨i,m,b⟩ := relative_waste z h l a iQ n w (fun i t => zero_lt_one.trans_le (v i t)) r f
  exact ⟨i,m,(v i (l m)).trans b⟩

end Frankl.FiniteThreshold
