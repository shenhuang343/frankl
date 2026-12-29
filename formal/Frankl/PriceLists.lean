module

public import Frankl.IntegralAlternative

/-!
# Two kinds of finite lists and their multiplicities
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Basket (T : Type) where
  slots : Type
  [fin : Fintype slots]
  draw : slots → T

attribute [instance] Basket.fin

variable {T : Type} [DecidableEq T] {R C : Type*}
  {d : R → Basket T} {b : C → Basket T}
  {k v : ℝ} {S : Finset T}

def Basket.labels (x : Basket T) := univ.image x.draw

def Basket.count (x : Basket T) (t : T) := #(univ.filter fun i => x.draw i=t)

noncomputable def Basket.total (x : Basket T) (p : T → ℝ) := ∑ i, p (x.draw i)

lemma Basket.zero_count (x : Basket T) {t : T} (h : t ∉ x.labels) : x.count t=0 := by
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun i a => h (mem_image.mpr ⟨i,mem_filter.mp a⟩)

omit [DecidableEq T] in
lemma Basket.continuous (x : Basket T) : Continuous x.total :=
  continuous_finsetSum _ fun i _ => continuous_apply (x.draw i)

noncomputable def extendZero (S : Finset T) (p : ↥S → ℝ) (t : T) :=
  if h : t ∈ S then p ⟨t,h⟩ else 0

lemma Basket.total_extend (x : Basket T) (p : ↥S → ℝ) :
    x.total (extendZero S p) = ∑ t : ↥S, p t*x.count t.val := by
  have e (t : ↥S) : p t*(x.count t.val:ℝ) =
      ∑ i, if x.draw i=t.val then p t else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [sum_congr rfl (fun t _ => e t),sum_comm,total]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x.draw i ∈ S
  · let u : ↥S := ⟨x.draw i,h⟩
    rw [extendZero,dite_eq_left h,sum_eq_single_of_mem u (mem_univ _) (fun t _ n =>
        ite_eq_right (fun a => n (Subtype.ext a.symm))),ite_eq_left (rfl : x.draw i=u.val)]
  rw [extendZero,dite_eq_right h]
  symm
  apply sum_eq_zero
  intro t _
  have a : x.draw i ≠ t.val := fun e => h (e.symm ▸ t.property)
  exact ite_eq_right a

variable {n : ℕ} (f : Fin n → R ⊕ C)

abbrev LeftSet := (univ.filter fun i => (f i).isLeft)
abbrev RightSet := (univ.filter fun i => ¬(f i).isLeft)

def lvalue (i : ↥(LeftSet f)) : R :=
  (f i.val).getLeft (mem_filter.mp i.property).2

def rvalue (i : ↥(RightSet f)) : C :=
  (f i.val).getRight (by
    have m : ¬ (f i.val).isLeft := (mem_filter.mp i.property).2
    cases e : f i.val <;> simp_all)

lemma split_lists (g : R ⊕ C → ℝ) :
    ∑ i, g (f i) = (∑ i : ↥(LeftSet f), g (Sum.inl (lvalue f i))) +
      ∑ i : ↥(RightSet f), g (Sum.inr (rvalue f i)) := by
  simp only [lvalue,rvalue,Sum.inl_getLeft,Sum.inr_getRight]
  rw [sum_coe_sort (LeftSet f) (fun i => g (f i)),
    sum_coe_sort (RightSet f) (fun i => g (f i))]
  exact (sum_filter_add_sum_filter_not ..).symm

end Frankl.FiniteThreshold
