module

public import Frankl.ListComparison

/-!
# Compactness for prices on an arbitrary set of labels
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : Type} [DecidableEq T] {R C : Type*}
  {d : R → Basket T} {b : C → Basket T}
  {k v : ℝ} {S : Finset T}

def Singles (b : C → Basket T) :=
  ∀ (p : T → ℝ) (v : ℝ), (∀ j, (b j).total p ≤ v) → ∀ x, p x ≤ v

lemma local_prices (h : Respects d b k v) (a : Singles b) (S : Finset T) :
    ∃ p ∈ Set.Icc (0:T → ℝ) (fun _ => v),
      (∀ i, (d i).labels ⊆ S → k ≤ (d i).total p) ∧
      ∀ j, (b j).total p ≤ v := by
  obtain ⟨p,m,g⟩ := comparison_price S h
  let q := extendZero S (fun t => p (some t))
  have c (j : C) : (b j).total q ≤ v*p none := by
    have w := g (.inr j)
    rw [pay_right] at w
    exact sub_nonneg.mp w
  have y := a _ _ c
  have n : ∀ x, 0 ≤ p x := m.1.1
  have z : 0 < p none := by
    by_contra! l
    have e := le_antisymm l (n none)
    have r (x : ↥S) : p (some x)=0 := by
      have t := y x.val
      rw [e,mul_zero] at t
      unfold q extendZero at t
      rw [dite_eq_left x.property] at t
      exact le_antisymm t (n _)
    have u : ∑ x, p x=1 := m.2
    simp [Fintype.sum_option,e,r] at u
  have e (l : Basket T) : l.total (fun x => q x / p none) = l.total q / p none := by
    simp only [Basket.total,sum_div]
  refine ⟨fun x => q x/p none,⟨fun i => ?_,fun i => (div_le_iff₀ z).mpr (y i)⟩,?_,?_⟩
  · apply div_nonneg _ z.le
    unfold q extendZero
    split
    · exact n _
    exact le_rfl
  · intro i w
    rw [e,le_div_iff₀ z]
    have t := g (.inl ⟨i,w⟩)
    rw [pay_left] at t
    exact sub_nonneg.mp t
  intro j
  rw [e,div_le_iff₀ z]
  exact c j

def ValidPrice (d : R → Basket T) (b : C → Basket T) (k v : ℝ) (p : T → ℝ) :=
  p ∈ Set.Icc 0 (fun _ => v) ∧ (∀ i, k ≤ (d i).total p) ∧ ∀ j, (b j).total p ≤ v

theorem list_prices (h : Respects d b k v) (a : Singles b) :
    ∃ p, ValidPrice d b k v p := by
  let U : R ⊕ C → Set (T → ℝ) :=
    Sum.elim (fun i => {p | (d i).total p < k}) (fun j => {p | v < (b j).total p})
  let V := Set.Icc (0:T → ℝ) (fun _ => v)
  have o (x) : IsOpen (U x) := by
    cases x with
    | inl i => exact isOpen_lt (d i).continuous continuous_const
    | inr j => exact isOpen_lt continuous_const (b j).continuous
  by_contra! q
  have e : V ⊆ ⋃ x, U x := by
    intro p w
    apply Set.mem_iUnion.mpr
    by_contra! n
    exact q p ⟨w,fun i => le_of_not_gt (n (.inl i)),fun j => le_of_not_gt (n (.inr j))⟩
  obtain ⟨F,u⟩ := isCompact_Icc.elim_finite_subcover U o e
  let f := Sum.elim (fun i => (d i).labels) (fun _ : C => (∅ : Finset T))
  obtain ⟨p,m,l,r⟩ := local_prices h a (F.biUnion f)
  obtain ⟨x,y⟩ := Set.mem_iUnion.mp (u m)
  obtain ⟨g,w⟩ := Set.mem_iUnion.mp y
  cases x with
  | inl i => exact (l i (subset_biUnion_of_mem f g)).not_gt w
  | inr j => exact (r j).not_gt w

end Frankl.FiniteThreshold
