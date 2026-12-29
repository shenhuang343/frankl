module

public import Frankl.RelativeWaste

/-!
# One deleted row suffices to create a relative margin
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β : Type*} [DecidableEq β] {E F L : Finset β} {M : β → α → α → ℝ}
  {y : α → ℝ} {D q R : ℝ} {a : ℕ}

def Controlled (V : Finset α) (A : α → α → ℝ) (y : α → ℝ) (D : ℝ) :=
  ∀ i ∈ V, ∀ j ∈ V, 0 < A i j → y i ≤ D*y j

omit [DecidableEq α] in
lemma Pieces.pick_relative (h : Pieces V E M D q) (r : Rows V (aggregate E M) y D q R)
    (c : Controlled V (aggregate E M) y D) (v : i ∈ V) :
    ∃ L : Finset β, L ⊆ E ∧ #L ≤ 1 ∧
      ∀ F ⊆ E \ L, y i ≤ D^2*(y i-applyTo V (aggregate F M) y i) := by
  have d := zero_le_one.trans r.bound
  by_cases x : ∃ e ∈ E, ∃ j ∈ V, 0 < M e i j
  · obtain ⟨e,a,j,hj,f⟩ := x
    refine ⟨{e},singleton_subset_iff.mpr a,by simp,fun F u => ?_⟩
    have n : 0 < aggregate E M i j := lt_of_lt_of_le f
      (single_le_sum (fun k b => (h k b i v j hj).2.1) a)
    have m : M e i j*y j ≤ applyTo V (M e) y i :=
      single_le_sum (fun k b => mul_nonneg (h e a i v k b).2.1 (r.unity _ b).le) hj
    have z : e ∉ F := fun t => (mem_sdiff.mp (u t)).2 (mem_singleton_self ..)
    have l := row_mono (fun _ b => h.mono (insert_subset a (u.trans sdiff_subset)) v b)
      (fun k b => ⟨(r.unity k b).le,le_rfl⟩)
    rw [aggregate_sum,sum_insert z,← aggregate_sum] at l
    have e' := mul_le_mul_of_nonneg_right ((h e a i v j hj).2.2 f) (r.unity j hj).le
    rw [one_mul,mul_assoc] at e'
    rw [sq,mul_assoc]
    exact (c i v j hj n).trans (mul_le_mul_of_nonneg_left
      (e'.trans (mul_le_mul_of_nonneg_left (by linarith only [m,l,r.strict i v]) d)) d)
  push Not at x
  refine ⟨∅,empty_subset _,by simp,fun F u => ?_⟩
  have o : applyTo V (aggregate F M) y i = 0 := by
    apply sum_eq_zero
    intro j hj
    have f : aggregate F M i j = 0 := sum_eq_zero fun e b =>
      le_antisymm (x e (mem_sdiff.mp (u b)).1 j hj) (h e (mem_sdiff.mp (u b)).1 i v j hj).2.1
    rw [f,zero_mul]
  rw [o,sub_zero]
  exact le_mul_of_one_le_left (r.unity i v).le (one_le_pow₀ r.bound)

omit [DecidableEq β] in
lemma Pieces.after_delete (h : Pieces V E M D q)
    (f : F ⊆ E) : Pruning V (aggregate E M) (aggregate F M) y D (#V) where
  less := fun _ x _ y => h.mono f x y
  meet := fun _ x b => absurd b (not_lt.mpr (card_le_card (sites_in x _ _)))


theorem Pieces.drop_relative (h : Pieces V E M D q) (r : Rows V (aggregate E M) y D q R)
    (c : Controlled V (aggregate E M) y D) (z : 0 < a) :
    ∃ F ⊆ E, (a+1)*(#E-#F) ≤ #V ∧
      ∀ i ∈ V, (∃ j ∈ sites V (aggregate E M) i a,
        y j ≤ (3*q)^a*gain V (aggregate F M) y 1 j) ∨
        (∃ j ∈ sites V (aggregate E M) i (2*a),
        y j ≤ D^2*gain V (aggregate F M) y 1 j) := by
  obtain ⟨S,v,g,b⟩ := close_targets _ z (fun i x l => surplus_reached r x l)
  choose! f hf using fun i (m : i ∈ S) => h.pick_relative r c (v m)
  let L := S.biUnion f
  have e : L ⊆ E := by
    intro x hx
    obtain ⟨i,m,n⟩ := mem_biUnion.mp hx
    exact (hf i m).1 n
  have d : E \ L ⊆ E := sdiff_subset
  refine ⟨E \ L,d,?_,?_⟩
  · have m : #L ≤ #S :=
      (card_biUnion_le).trans ((sum_le_sum (fun i t => (hf i t).2.1)).trans_eq (by simp))
    rw [card_sdiff_of_subset e,Nat.sub_sub_self (card_le_card e)]
    exact (Nat.mul_le_mul_left _ m).trans g
  intro i x
  obtain ⟨j,t,u⟩|⟨j,t,u⟩ := b i x
  · have k := (h.after_delete d).initial r (sites_in x _ _ t)
    have w := r.denom
    refine Or.inl ⟨j,t,?_⟩
    change y j ≤ (3*q)^a*(y j-applyTo V (aggregate (E \ L) M) y j)
    exact (mem_filter.mp u).2.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left k _) (by positivity))
  exact Or.inr ⟨j,t,(hf j u).2.2 _ (sdiff_subset_sdiff Subset.rfl
    (subset_biUnion_of_mem f u))⟩

end Frankl.FiniteThreshold
