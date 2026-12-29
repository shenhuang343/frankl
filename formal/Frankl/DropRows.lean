module

public import Frankl.FewMarks

/-!
# Deleting at most one row for each selected point
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β : Type*} [DecidableEq β] {E F L : Finset β} {M : β → α → α → ℝ}
  {y : α → ℝ} {D q R : ℝ} {a t : ℕ}

noncomputable def aggregate (E : Finset β) (M : β → α → α → ℝ) (i j : α) :=
  ∑ e ∈ E, M e i j

def Pieces (V : Finset α) (E : Finset β) (M : β → α → α → ℝ) (D q : ℝ) :=
  ∀ e ∈ E, ∀ i ∈ V, ∀ j ∈ V,
    (∃ z : ℤ, q*M e i j = z) ∧ 0 ≤ M e i j ∧ (0 < M e i j → 1 ≤ D*M e i j)

omit [DecidableEq α] [DecidableEq β] in
lemma aggregate_sum (V : Finset α) (E : Finset β) (M : β → α → α → ℝ) (y : α → ℝ) (i : α) :
    applyTo V (aggregate E M) y i = ∑ e ∈ E, applyTo V (M e) y i := by
  simp only [applyTo,aggregate,sum_mul]
  rw [sum_comm]

omit [DecidableEq α] [DecidableEq β] in
lemma Pieces.mono (h : Pieces V E M D q) (u : F ⊆ E) (v : i ∈ V) (z : j ∈ V) :
    0 ≤ aggregate F M i j ∧ aggregate F M i j ≤ aggregate E M i j :=
  ⟨sum_nonneg fun e g => (h e (u g) i v j z).2.1,
    sum_le_sum_of_subset_of_nonneg u fun e g _ => (h e g i v j z).2.1⟩

omit [DecidableEq α] [DecidableEq β] in
lemma Pieces.rows (h : Pieces V E M D q) (u : 1 ≤ q) (w : ∃ n : ℤ, q=n)
    (d : 1 ≤ D) (g : ∀ i ∈ V, 1 ≤ y i ∧ y i ≤ R)
    (p : ∀ i ∈ V, applyTo V (aggregate E M) y i < y i) :
    Rows V (aggregate E M) y D q R := by
  refine ⟨u,w,?_,d,g,fun _ x _ b => (h.mono Subset.rfl x b).1,?_,p⟩
  · intro i hi j hj
    choose! c hc using fun e a => (h e a i hi j hj).1
    exact ⟨∑ e ∈ E, c e,by simp only [aggregate,mul_sum,Int.cast_sum];exact sum_congr rfl hc⟩
  intro i hi j hj b
  have x' : ∃ e ∈ E, 0 < M e i j := by
    by_contra! o
    exact b.not_ge (sum_nonpos o)
  obtain ⟨e,a,x⟩ := x'
  exact ((h e a i hi j hj).2.2 x).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (fun l hl => (h l hl i hi j hj).2.1) a)
    (zero_le_one.trans d))

omit [DecidableEq α] in
lemma Pieces.pick (h : Pieces V E M D q) (r : Rows V (aggregate E M) y D q R)
    (v : i ∈ V) : ∃ L : Finset β, L ⊆ E ∧ #L ≤ 1 ∧
      ∀ F ⊆ E \ L, 1 ≤ D*(y i-applyTo V (aggregate F M) y i) := by
  have d := zero_le_one.trans r.bound
  by_cases x : ∃ e ∈ E, ∃ j ∈ V, 0 < M e i j
  · obtain ⟨e,a,j,hj,f⟩ := x
    refine ⟨{e},singleton_subset_iff.mpr a,by simp,fun F u => ?_⟩
    have m : M e i j ≤ applyTo V (M e) y i :=
      (le_mul_of_one_le_right f.le (r.weight j hj).1).trans
        (single_le_sum (fun k b => mul_nonneg (h e a i v k b).2.1 (r.unity _ b).le) hj)
    have z : e ∉ F := fun t => (mem_sdiff.mp (u t)).2 (mem_singleton_self ..)
    have l := row_mono (fun _ b => h.mono (insert_subset a (u.trans sdiff_subset)) v b)
      (fun k b => ⟨(r.unity k b).le,le_rfl⟩)
    rw [aggregate_sum,sum_insert z,← aggregate_sum] at l
    exact ((h e a i v j hj).2.2 f).trans
      (mul_le_mul_of_nonneg_left (by linarith only [m,l,r.strict _ v]) d)
  push Not at x
  refine ⟨∅,empty_subset _,by simp,fun F u => ?_⟩
  have o : applyTo V (aggregate F M) y i = 0 := by
    apply sum_eq_zero
    intro j hj
    have f : aggregate F M i j = 0 := sum_eq_zero fun e b =>
      le_antisymm (x e (mem_sdiff.mp (u b)).1 j hj) (h e (mem_sdiff.mp (u b)).1 i v j hj).2.1
    rw [f,zero_mul]
  rw [o,sub_zero]
  exact one_le_mul_of_one_le_of_one_le r.bound (r.weight i v).1



theorem Pieces.delete (h : Pieces V E M D q) (r : Rows V (aggregate E M) y D q R)
    (z : 0 < a) (u : a ≤ 2^t) :
    ∃ F ⊆ E, a*(#E-#F) ≤ 2* #V ∧ Pruning V (aggregate E M) (aggregate F M) y D (a*t) := by
  obtain ⟨S,v,g,b⟩ := cover_sites (aggregate E M) V z u
  choose! c hc using fun i (y : i ∈ S) => h.pick r (v y)
  let L := S.biUnion c
  have e : L ⊆ E := by
    intro x hx
    obtain ⟨i,m,n⟩ := mem_biUnion.mp hx
    exact (hc i m).1 n
  have f : E \ L ⊆ E := sdiff_subset
  refine ⟨E \ L,f,?_,fun i x j y => h.mono f x y,?_⟩
  · have m : #L ≤ #S :=
      (card_biUnion_le).trans ((sum_le_sum (fun i a => (hc i a).2.1)).trans_eq (by simp))
    rw [card_sdiff_of_subset e,Nat.sub_sub_self (card_le_card e)]
    exact (Nat.mul_le_mul_left _ m).trans g
  intro i x l
  obtain ⟨j,a',f'⟩ := b i x l
  refine ⟨j,a',(hc j f').2.2 _ ?_⟩
  exact sdiff_subset_sdiff Subset.rfl (fun w y => mem_biUnion.mpr ⟨j,f',y⟩)

theorem Pieces.integral (h : Pieces V E M D q) (r : Rows V (aggregate E M) y D q R)
    (z : 0 < a) (u : a ≤ 2^t) :
    ∃ F ⊆ E, a*(#E-#F) ≤ 2* #V ∧ ∃ w : α → ℕ, ∀ i ∈ V, 0 < w i ∧
      (w i:ℝ) ≤ multiplier q D (a*t) * (↑(a*t : ℕ)+1)*R ∧
      (∑ e ∈ F, applyTo V (M e) (fun j => w j) i) < w i := by
  obtain ⟨F,f,g,p⟩ := h.delete r z u
  obtain ⟨w,v⟩ := p.round r
  exact ⟨F,f,g,w,fun i x => ⟨(v i x).1,(v i x).2.1,by rw [← aggregate_sum];exact (v i x).2.2⟩⟩


end Frankl.FiniteThreshold
