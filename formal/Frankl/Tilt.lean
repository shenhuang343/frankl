module

public import Frankl.Distances
public import Frankl.Majorant
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Choosing the input law in the column estimates

Four score functions of the missing weight. The simplex minimum
determines the tilted law and the frequencies at its positive columns.
The two tangent estimates control its normalizing constant.
-/

@[expose] public section
noncomputable section
namespace Frankl.Tilt
open Finset Filter Topology
open Frankl.Finite (Separated col avoid maximal)
open Frankl.Intrinsic (miss deficit)

inductive Kind
| mix | square | cube | fourth

def F : Kind → ℝ → ℝ
| .mix => fun y => (y+y^2+6*y^3)/8
| .square => fun y => y^2
| .cube => fun y => y^3
| .fourth => fun y => y^4

def slope : Kind → ℝ → ℝ
| .mix => fun y => (1+2*y+18*y^2)/8
| .square => fun y => 2*y
| .cube => fun y => 3*y^2
| .fourth => fun y => 4*y^3

def primitive : Kind → ℝ → ℝ
| .mix => fun y => (y^2/2 + y^3/3 + 6*(y^4/4))/8
| .square => fun y => y^3/3
| .cube => fun y => y^4/4
| .fourth => fun y => y^5/5

lemma positive (k : Kind) {x : ℝ} (hx : 0 < x) : 0 < F k x := by
  cases k <;> simp only [F] <;> positivity

lemma nonneg (k : Kind) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ F k x := by
  cases k <;> simp only [F] <;> positivity

lemma slope_nonneg (k : Kind) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ slope k x := by
  cases k <;> simp only [slope] <;> positivity

lemma differentiate (k : Kind) (x : ℝ) :
    HasDerivAt (primitive k) (F k x) x := by
  have h := hasDerivAt_id' x
  have h2 := (h.pow 2).div_const 2
  have h3 := (h.pow 3).div_const 3
  have h4 := (h.pow 4).div_const 4
  cases k
  · convert ((h2.add h3).add (h4.const_mul 6)).div_const 8 using 1
    · rfl
    · norm_num [F]
  · convert h3 using 1
    · rfl
    · norm_num [F]
  · convert h4 using 1
    · rfl
    · norm_num [F]
  · convert (h.pow 5).div_const 5 using 1
    · rfl
    · norm_num [F]

lemma tangent (k : Kind) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    F k z + slope k z*(y-z) ≤ F k y := by
  cases k <;> simp only [F,slope]
  · linarith only [mul_nonneg (sq_nonneg (y-z)) (show 0 ≤ 6*y+12*z+1 by positivity)]
  · linarith only [sq_nonneg (y-z)]
  · linarith only [mul_nonneg (sq_nonneg (y-z)) (show 0 ≤ y+2*z by positivity)]
  · linarith only [mul_nonneg (sq_nonneg (y-z)) (show 0 ≤ y^2+2*y*z+3*z^2 by positivity)]

lemma inverse_tangent (k : Kind) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    F k y*F k z - F k y*slope k z*(y-z) ≤ F k z^2 := by
  cases k <;> simp only [F,slope]
  · have h : 0 ≤ 108*y^2*z^2+12*y^2*z+6*y^2+72*y*z^3+24*y*z^2+2*y*z+y+
        36*z^4+12*z^3+13*z^2+2*z+1 := by positivity
    linarith only [mul_nonneg (sq_nonneg (y-z)) h]
  · have h : 0 ≤ 2*y*z+z^2 := by positivity
    linarith only [mul_nonneg (sq_nonneg (y-z)) h]
  · have h : 0 ≤ 3*y^2*z^2+2*y*z^3+z^4 := by positivity
    linarith only [mul_nonneg (sq_nonneg (y-z)) h]
  · have h : 0 ≤ 4*y^3*z^3+3*y^2*z^4+2*y*z^5+z^6 := by positivity
    linarith only [mul_nonneg (sq_nonneg (y-z)) h]

lemma right_min {f : ℝ → ℝ} {x : ℝ} (h : HasDerivAt f x 0)
    (m : ∀ t : ℝ, 0 < t → t ≤ 1 → f 0 ≤ f t) : 0 ≤ x := by
  apply ge_of_tendsto h.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht tu
  change 0 < t at ht
  change t < 1 at tu
  simpa only [zero_add, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (m t ht tu.le))

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {A : Finset (Finset ι)} {w : ι → ℝ} {i : ι}

structure Optimal (k : Kind) (A : Finset (Finset ι)) (w : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  minimum : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 →
      ∑ X ∈ A, primitive k (deficit w X) ≤ ∑ X ∈ A, primitive k (deficit v X)

theorem optimal_exists (k : Kind) [Nonempty ι] (A : Finset (Finset ι)) :
    ∃ w, Optimal k A w := by
  let f := fun v : ι → ℝ => ∑ X ∈ A, primitive k (deficit v X)
  have cont : Continuous f := by
    have hp : Continuous (primitive k) := continuous_iff_continuousAt.mpr
      (fun v => (differentiate k v).continuousAt)
    exact continuous_finsetSum _ fun X _ => hp.comp (show Continuous (fun v => deficit v X) from
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
  let S := Set.Icc (0 : ι → ℝ) (fun _ => 1) ∩ {v | ∑ i, v i = 1}
  have valid (u : ι → ℝ) (hu : ∀ j, 0 ≤ u j) (ht : ∑ j, u j = 1) : u ∈ S := by
    refine ⟨⟨hu,fun j => ?_⟩,ht⟩
    change u j ≤ 1
    rw [← ht]
    exact single_le_sum (f := u) (fun z _ => hu z) (mem_univ j)
  have hn : S.Nonempty := by
    let i := Classical.arbitrary ι
    refine ⟨_,valid (fun j => if i=j then 1 else 0) ?_ ?_⟩
    · intro j
      split <;> norm_num
    · simp
  have hc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  obtain ⟨v,hv,low⟩ := hc.exists_isMinOn hn cont.continuousOn
  exact ⟨v,hv.1.1,hv.2,fun u hu ht => low (valid u hu ht)⟩

variable {k : Kind}

lemma deficit_nn (h : Optimal k A w) (X : Finset ι) : 0 ≤ deficit w X := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (h.nn j) (by unfold miss; split <;> norm_num)

/-- Every omission frequency under the tilted law is at least its
weighted mean. Both sides still have the common normalizing factor. -/
theorem minimum_omission (h : Optimal k A w) (i : ι) :
    ∑ X ∈ A, F k (deficit w X) * deficit w X ≤ ∑ X ∈ A, F k (deficit w X) * miss X i := by
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  let D (X : Finset ι) := miss X i - deficit w X
  let f (t : ℝ) := ∑ X ∈ A, primitive k (deficit w X + t * D X)
  have hf : HasDerivAt f (∑ X ∈ A, (F k (deficit w X)*miss X i -
      F k (deficit w X)*deficit w X)) 0 := by
    unfold f
    apply HasDerivAt.fun_sum
    intro X _
    have hg := ((hasDerivAt_id' (0 : ℝ)).mul_const (D X)).const_add (deficit w X)
    have hg' := (differentiate k _).comp (0 : ℝ) hg
    simpa only [Function.comp_def,zero_mul,add_zero,one_mul,D,mul_sub,sub_zero] using hg'
  apply right_min hf
  intro t ht hu
  let v (j : ι) := (1-t)*w j + if i=j then t else 0
  have hn (j : ι) : 0 ≤ v j := by
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (h.nn j))
      (by split; exact ht.le; exact le_rfl)
  have hv : ∑ j, v j = 1 := by
    simp only [v,sum_add_distrib,← mul_sum,h.total]
    simp
  have hvx (X : Finset ι) : deficit v X = deficit w X + t * D X := by
    simp only [deficit, v, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    unfold D deficit
    ring
  simpa only [f,hvx,zero_mul,add_zero] using h.minimum v hn hv

theorem equal_on_support (h : Optimal k A w) (hi : 0 < w i) :
    ∑ X ∈ A, F k (deficit w X) * deficit w X = ∑ X ∈ A, F k (deficit w X) * miss X i := by
  let z := ∑ X ∈ A, F k (deficit w X) * deficit w X
  let g (j : ι) := ∑ X ∈ A, F k (deficit w X) * miss X j
  have mean : ∑ j, w j * g j = z := by
    simp only [g,mul_sum]
    rw [sum_comm]
    unfold z
    apply sum_congr rfl
    intro X _
    calc
      _ = ∑ j, F k (deficit w X) * (w j * miss X j) := sum_congr rfl fun _ _ => by ring
      _ = F k (deficit w X) * deficit w X := by rw [← mul_sum]; rfl
  apply le_antisymm (minimum_omission h i)
  by_contra! ht
  have bad : ∑ j, w j * z < ∑ j, w j * g j :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (minimum_omission h j) (h.nn j))
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left ht hi⟩
  rw [← sum_mul,h.total,one_mul,mean] at bad
  exact (lt_irrefl _ bad)

theorem support_maximal (h : Optimal k A w) (sep : Separated A)
    (hi : 0 < w i) : maximal A i := by
  intro j sub
  apply sep.distinct
  apply Subset.antisymm sub
  intro Y hY
  obtain ⟨ha,hj⟩ := mem_filter.mp hY
  apply mem_filter.mpr
  refine ⟨ha,?_⟩
  by_contra hiy
  have dy : 0 < deficit w Y := by
    have p : 0 < w i * miss Y i := by simpa [miss,hiy] using hi
    exact p.trans_le (single_le_sum (f := fun z => w z * miss Y z)
      (fun z _ => mul_nonneg (h.nn z) (by unfold miss; split <;> norm_num)) (mem_univ _))
  have contra : ∑ X ∈ A, F k (deficit w X) * miss X j < ∑ X ∈ A, F k (deficit w X) * miss X i := by
    apply sum_lt_sum
    · intro X hX
      apply mul_le_mul_of_nonneg_left _ (nonneg k (deficit_nn h X))
      by_cases hii : i ∈ X
      · have hjj := (mem_filter.mp (sub (mem_filter.mpr ⟨hX,hii⟩))).2
        simp [miss,hii,hjj]
      · simp only [miss,ite_eq_right hii]
        split <;> norm_num
    · exact ⟨Y,ha,by simpa [miss,hiy,hj] using positive k dy⟩
  rw [← equal_on_support h hi] at contra
  exact (not_lt_of_ge (minimum_omission h j)) contra

section Normalize
variable {Ω : Type*} (k : Kind) (s : Finset Ω) (y : Ω → ℝ) (hn : ∀ a ∈ s, 0 ≤ y a)

include hn

lemma normalizer_lower (h : (#s : ℝ) / 2 ≤ ∑ a ∈ s, y a) :
    (#s : ℝ)*F k (1/2) ≤ ∑ a ∈ s, F k (y a) := by
  have hb : ∑ a ∈ s, (F k (1/2)+slope k (1/2)*(y a-1/2)) ≤
      ∑ a ∈ s, F k (y a) :=
    sum_le_sum fun a ha => tangent k (hn a ha) (by norm_num)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hb
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (slope_nonneg k (by norm_num)) (by linarith only [h]))) hb

lemma normalizer_upper {v : ℝ} (hv : 0 < v)
    (h : ∑ a ∈ s, F k (y a)*y a = (∑ a ∈ s, F k (y a))*v) :
    (∑ a ∈ s, F k (y a)) ≤ (#s : ℝ)*F k v := by
  have hb : ∑ a ∈ s, (F k (y a)*F k v - (F k (y a)*y a - F k (y a)*v)*slope k v)
      ≤ ∑ _a ∈ s, (F k v)^2 := by
    apply sum_le_sum
    intro a ha
    linarith only [inverse_tangent k (hn a ha) hv.le]
  rw [sum_sub_distrib,← sum_mul,← sum_mul,sum_sub_distrib,← sum_mul,h,
      sub_self,zero_mul,sub_zero,sum_const,nsmul_eq_mul,sq,← mul_assoc] at hb
  exact le_of_mul_le_mul_right hb (positive k hv)

theorem mass_window {v : ℝ} (hv : 0 < v)
    (ne : s.Nonempty) (h : (#s : ℝ) / 2 ≤ ∑ a ∈ s, y a)
    (hs : ∑ a ∈ s, F k (y a)*y a = (∑ a ∈ s, F k (y a))*v) :
    1/F k v ≤ (#s : ℝ)/(∑ a ∈ s, F k (y a)) ∧
    (#s : ℝ)/(∑ a ∈ s, F k (y a)) ≤ 1/F k (1/2) := by
  have hl := normalizer_lower k s y hn h
  have hu := normalizer_upper k s y hn hv hs
  have hc : 0 < (#s : ℝ) := by exact_mod_cast card_pos.mpr ne
  have hp := positive k (show 0 < (1:ℝ)/2 by norm_num)
  have hf := (mul_pos hc hp).trans_le hl
  rw [div_le_div_iff₀ (positive k hv) hf,div_le_div_iff₀ hf hp,one_mul]
  exact ⟨hu,hl⟩

end Normalize

theorem marked_block (h : Optimal k A w) (sep : Separated A)
    (ne : A.Nonempty) {M : Finset ι} (hm : ∀ i, i ∈ M ↔ maximal A i) :
    ∃ T ⊆ A, #T = #(A.filter (M ⊆ ·)) + #M ∧
      Fintype.card ι + 1 ≤ #T ∧ ∑ X ∈ T, deficit w X = 1 := by
  obtain ⟨T,hsub,ht,hb,ha⟩ := Frankl.Intrinsic.deletion_block sep ne hm
  refine ⟨T,hsub,ht,hb,?_⟩
  unfold deficit
  rw [sum_comm, ← h.total]
  refine sum_congr rfl ?_
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  have h₁ := ha i ((hm i).mpr (support_maximal h sep ((h.nn i).lt_of_ne (Ne.symm hi))))
  have ho : ∑ X ∈ T, miss X i = 1 := by
    calc
      _ = ∑ _ ∈ avoid T i, (1 : ℝ) := by
        rw [avoid,sum_filter]
        exact sum_congr rfl fun X _ => by simp [miss]
      _ = 1 := by simp [h₁]
  rw [← mul_sum,ho,mul_one]

end Frankl.Tilt
