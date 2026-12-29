module

public import Frankl.ExactBias

/-!
# A uniform integer decrease from the transposed system
-/

@[expose] public section
namespace Frankl.SignedFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces AtomFC Restricted SmallExtension Matrix

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


section MatrixBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  {m : ℕ} {B : ℝ}

omit [DecidableEq ι] in
lemma scaled_one (u : 0 < B) (s : Fintype.card ι ≤ m^2) (h : 0 < m) :
    ((B / m) • (1 : ι → ℝ)) ⬝ᵥ ((B / m) • (1 : ι → ℝ)) ≤ B^2 := by
  simp only [dotProduct,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
    sum_const,card_univ,nsmul_eq_mul,← pow_two,div_pow]
  have r : (Fintype.card ι:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast s
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (B^2)]
  exact mul_le_mul_of_nonneg_right r (by positivity)

lemma ones_bound (u : 0 < B) (s : Fintype.card ι ≤ m^2) (h : 0 < m)
    (x : ∀ i, M i ⬝ᵥ M i ≤ B^2) (i : ι) :
    B*|Mᵀ.cramer (1 : ι → ℝ) i| ≤ m * B^Fintype.card ι := by
  have r : |(M.updateRow i ((B / m) • (1 : ι → ℝ))).det| ≤ B^Fintype.card ι := by
    apply square_det_bound _ u.le
    intro j
    by_cases e : j = i
    · rw [e,updateRow_self]
      exact scaled_one u s h
    rw [updateRow_ne e]
    exact x j
  rw [det_updateRow_smul,abs_mul,abs_of_pos (by positivity : 0 < B / (m:ℝ)),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at r
  rw [cramer_transpose_apply,mul_comm (m:ℝ)]
  exact r

theorem common_drop (k : ι) (s : StrictRows M) (a : ∀ i, ParityRow (M i))
    (x : ∀ i, M i ⬝ᵥ M i ≤ ((2:ℝ)^(Fintype.card ι - 1))^2)
    (l : Fintype.card ι ≤ m^2) :
    ∃ (D : ℕ) (c : ι → ℕ), 0 < D ∧ D ≤ 2^((Fintype.card ι - 1)^2) ∧
      (∀ i, 2^(Fintype.card ι - 1) * c i ≤ m * 2^((Fintype.card ι - 1)^2)) ∧
      ∀ j, ∑ i, (c i:ℝ)*M i j = D := by
  let B : ℝ := 2^(Fintype.card ι - 1)
  have u : 0 < B := by unfold B;positivity
  have v := Fintype.card_pos_iff.mpr ⟨k⟩
  have b : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e] at l;norm_num at l;omega
  have r : B^Fintype.card ι = B * (2:ℝ)^((Fintype.card ι - 1)^2) := by
    rw [sq,pow_mul]
    change B^Fintype.card ι = B * B^(Fintype.card ι - 1)
    rw [mul_comm,← pow_succ,Nat.sub_add_cancel v]
  obtain ⟨D,e⟩ := det_multiple k a
  have t : 0 < D := by
    by_contra! g
    rw [Nat.eq_zero_of_le_zero g,Nat.cast_zero,mul_zero] at e
    exact (M.isUnit_iff_isUnit_det.mp (row_unit s)).ne_zero (abs_eq_zero.mp e)
  have w (i : ι) : ∃ q : ℕ, |Mᵀ.cramer (1 : ι → ℝ) i| = B * q := by
    rw [cramer_transpose_apply]
    refine det_multiple k (fun j => ?_)
    by_cases h : j = i
    · rw [h,updateRow_self]
      exact ⟨1,fun _ => ⟨0,by norm_num⟩⟩
    rw [updateRow_ne h]
    exact a j
  choose c g using w
  refine ⟨D,c,t,?_,fun i => ?_,fun j => ?_⟩
  · have f : B * D ≤ B^Fintype.card ι := by rw [← e];exact square_det_bound M u.le x
    rw [r] at f
    exact_mod_cast (le_of_mul_le_mul_left f u)
  · have f := ones_bound u l b x i
    rw [g,r,mul_left_comm (m:ℝ)] at f
    unfold B at f u
    exact_mod_cast (le_of_mul_le_mul_left f u)
  have f := congrFun (abs_cramer s (show 0 ≤ (1 : ι → ℝ) from fun _ => zero_le_one)) j
  change (∑ i, M i j * |Mᵀ.cramer (1 : ι → ℝ) i|) = |M.det| * 1 at f
  rw [mul_one,e] at f
  simp only [g] at f
  apply mul_left_cancel₀ u.ne'
  rw [mul_sum]
  exact (sum_congr rfl (fun _ _ => by ring)).trans f

end MatrixBounds



variable {m : ℕ}

theorem drop_tests (p : P ⊆ V.powerset) (v : V.Nonempty) (f : ¬ Certificate V P)
    (l : #V ≤ m^2) :
    ∃ (T : α → CubeFamily α) (a : α → ℕ) (D : ℕ), (∀ i ∈ V, Simple V P i (T i)) ∧
      0 < D ∧ D ≤ 2^((#V-1)^2) ∧
      (∀ i ∈ V, 2^(#V-1)*a i ≤ m*2^((#V-1)^2)) ∧
      ∀ j ∈ V, (∑ i ∈ V, (a i:ℤ) * bias (T i) j) = -(D:ℤ) := by
  obtain ⟨q,u,d,e,h⟩ := alternative p v f
  choose! T t z using h
  obtain ⟨i,hi⟩ := v
  obtain ⟨D,w,y,g,b,r⟩ := common_drop ⟨i,hi⟩ (losses_strict u e t z) (loss_parity V T)
    (fun j => by rw [Fintype.card_coe];exact loss_bound ⟨i,hi⟩ t j)
    (m:=m) (by rwa [Fintype.card_coe])
  let a (i : α) := if l : i ∈ V then w ⟨i,l⟩ else 0
  have k (i : ↥V) : a i.val = w i := by simp [a]
  refine ⟨T,a,D,t,y,by simpa using g,fun j hj => ?_,fun j hj => ?_⟩
  · simpa only [← k, Fintype.card_coe] using b ⟨j,hj⟩
  have o := r ⟨j,hj⟩
  simp only [← k,losses,of_apply,mul_neg,sum_neg_distrib] at o
  rw [sum_coe_sort V (fun i => (a i:ℝ)*mark j (T i)),neg_eq_iff_eq_neg] at o
  simp_rw [← to_mark] at o
  exact_mod_cast o


end Frankl.SignedFC
