module

public import Frankl.PriceLists

/-!
# Finite coordinate restrictions of the list inequalities
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : Type} [DecidableEq T] {R C : Type*}
  {d : R → Basket T} {b : C → Basket T}
  {k v : ℝ} {S : Finset T}

abbrev Inside (d : R → Basket T) (S : Finset T) := {i : R // (d i).labels ⊆ S}

def Respects (d : R → Basket T) (b : C → Basket T) (k v : ℝ) :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (f : A → R) (g : B → C),
    (∀ t, ∑ i, (d (f i)).count t ≤ ∑ j, (b (g j)).count t) →
    (Fintype.card A:ℝ)*k ≤ v*Fintype.card B

noncomputable def balance (d : R → Basket T) (b : C → Basket T) (k v : ℝ) (S : Finset T) :
    Inside d S ⊕ C → Option ↥S → ℝ
  | .inl _, none => -k
  | .inr _, none => v
  | .inl i, some t => (d i.val).count t.val
  | .inr j, some t => -((b j).count t.val:ℝ)

lemma comparison_price (S : Finset T) (h : Respects d b k v) :
    ∃ p ∈ simplex (univ : Finset (Option ↥S)),
      ∀ l, 0 ≤ ∑ i, p i * balance d b k v S l i := by
  rw [nonnegative_prices_iff]
  intro n f
  by_contra! a
  let D := fun i : ↥(LeftSet f) => (lvalue f i).val
  let G := rvalue f
  have w := h _ _ D G (by
    intro t
    by_cases e : t ∈ S
    · let j := some (⟨t,e⟩ : ↥S)
      have x := a j
      rw [split_lists f (fun u => balance d b k v S u j)] at x
      simp only [balance,j,sum_neg_distrib,← Nat.cast_sum,← sub_eq_add_neg,sub_neg] at x
      exact le_of_lt (Nat.cast_lt.mp x)
    have z (i : ↥(LeftSet f)) : (d (D i)).count t=0 :=
      (d (D i)).zero_count (fun g => e ((lvalue f i).property g))
    simp only [z,sum_const_zero,Nat.zero_le])
  have y := a none
  rw [split_lists f (fun u => balance d b k v S u none)] at y
  simp only [balance,sum_const,card_univ,nsmul_eq_mul] at y
  linarith only [w,y]

variable {p : Option ↥S → ℝ}

lemma pay_left (i : Inside d S) :
    (∑ t, p t * balance d b k v S (.inl i) t) =
    (d i.val).total (extendZero S fun t => p (some t))-k*p none := by
  rw [Fintype.sum_option,Basket.total_extend]
  simp only [balance]
  ring

lemma pay_right (j : C) :
    (∑ t, p t * balance d b k v S (.inr j) t) =
    v*p none-(b j).total (extendZero S fun t => p (some t)) := by
  rw [Fintype.sum_option,Basket.total_extend]
  simp only [balance,mul_neg,sum_neg_distrib]
  ring

end Frankl.FiniteThreshold
