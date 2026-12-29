module

public import Frankl.StrictFailure

/-!
# Packing slots with local witness subsets
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Table (r : ℕ) (ι α β : Type) [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [DecidableEq β] where
  pt : ι → α
  line : ι → β
  live : Finset ι
  w : α → ℝ
  pos : ∀ x, 0 < w x
  menu : ι → Finset ι
  size : ∀ y, #(univ.filter fun i => line i=y) = r+1
  choice : ∀ i, (menu i).Nonempty ∧ menu i ⊆ live ∧
    ∀ j ∈ menu i, line j=line i ∧ j ≠ i
  cheap : ∀ x, (∑ i ∈ live with pt i = x, FactorCosts.price (w ∘ pt) (menu i)) < w x

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  {r : ℕ} (p : Table r ι α β)

def Table.full := p.live = univ

noncomputable def Table.fee (i : ι) := FactorCosts.price (p.w ∘ p.pt) (p.menu i)

lemma Table.fee_nonneg (i : ι) : 0 ≤ p.fee i :=
  price_nonneg (fun _ => (p.pos _).le) _

variable (a : ℕ)

abbrev Enlarged (α : Type) (a : ℕ) := Option (α × Fin a)

def Table.copyPt (j : ι × Fin a) : Enlarged α a :=
  if j.1 ∈ p.live then some (p.pt j.1,j.2) else none

def Table.copyLine (j : ι × Fin a) : β × Fin a :=
  (p.line j.1,j.2)

def Table.copyMenu (j : ι × Fin a) :=
  (p.menu j.1).image fun i => (i,j.2)

noncomputable def Table.costly : ℝ :=
  1+∑ j : ι × Fin a, p.fee j.1

noncomputable def Table.copyWeight (x : Enlarged α a) :=
  match x with
  | some u => p.w u.1
  | none => p.costly a

lemma Table.price_copy (j : ι × Fin a) :
    FactorCosts.price (p.copyWeight a ∘ p.copyPt a) (p.copyMenu a j) = p.fee j.1 := by
  apply copy_price (fun i _ k _ e => congrArg Prod.fst e)
  intro i h
  have d := (p.choice j.1).2.1 h
  simp [copyWeight,copyPt,d]

lemma Table.copy_size (x : β × Fin a) :
    #(univ.filter fun j => p.copyLine a j=x) = r+1 := by
  have e : (univ.filter fun j => p.copyLine a j=x) =
      (univ.filter fun i => p.line i=x.1).image (fun i => (i,x.2)) := by
    ext j
    simp [copyLine,Prod.ext_iff]
    exact fun _ => eq_comm
  rw [e,card_image_of_injective _ (fun i k e => congrArg Prod.fst e),p.size]



lemma Table.copy_spend (x : Enlarged α a) :
    (∑ j : ι × Fin a with p.copyPt a j=x,
      FactorCosts.price (p.copyWeight a ∘ p.copyPt a) (p.copyMenu a j)) < p.copyWeight a x := by
  simp only [p.price_copy]
  cases x with
  | none =>
    have m := sum_le_sum_of_subset_of_nonneg (f:=fun j : ι × Fin a => p.fee j.1)
      (filter_subset (fun j => p.copyPt a j=none) univ) (fun j _ _ => p.fee_nonneg j.1)
    exact lt_of_le_of_lt m (lt_one_add _)
  | some u =>
    have e : (univ.filter fun j => p.copyPt a j=some u) =
        (p.live.filter fun i => p.pt i=u.1).image (fun i => (i,u.2)) := by
      ext j
      by_cases m : j.1 ∈ p.live <;> simp [copyPt,m,Prod.ext_iff]
      exact fun _ => eq_comm
    rw [e,sum_image (fun i _ k _ e => congrArg Prod.fst e)]
    exact p.cheap u.1

noncomputable def Table.copy : Table r (ι × Fin a) (Enlarged α a) (β × Fin a) where
  pt := p.copyPt a
  line := p.copyLine a
  live := univ
  w := p.copyWeight a
  pos := by
    intro x
    cases x with
    | some u => exact p.pos _
    | none =>
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (sum_nonneg fun j _ => p.fee_nonneg j.1)
  menu := p.copyMenu a
  size := p.copy_size a
  choice := by
    intro j
    obtain ⟨w,_,v⟩ := p.choice j.1
    refine ⟨w.image _,subset_univ _,fun i h => ?_⟩
    obtain ⟨k,k',rfl⟩ := mem_image.mp h
    exact ⟨Prod.ext (v k k').1 rfl,fun e => (v k k').2 (congrArg Prod.fst e)⟩
  cheap := p.copy_spend a

lemma Table.copy_full : (p.copy a).full := rfl


end Frankl.FiniteThreshold
