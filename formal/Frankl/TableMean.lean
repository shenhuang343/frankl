module

public import Frankl.TableBudget

/-!
# The value of any packing pattern is a lower bound
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  {r : ℕ} (p : Table r ι α β)
variable [Fintype α] [Fintype β] {v : ℝ}

lemma Table.support_count : #p.support ≤ Fintype.card α * Fintype.card (Copies ι) := by
  rw [← Fintype.card_prod,← card_univ]
  let f := fun x : Node α ι => (x.1,x.2.1)
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro x hx y hy e
  have a : x.1 = y.1 := congrArg (fun j : α × Copies ι => j.1) e
  have b : x.2.1 = y.2.1 := congrArg (fun j : α × Copies ι => j.2) e
  exact Prod.ext a
    (Prod.ext b ((p.used hx).trans (p.used hy).symm))

lemma Table.bound_full [Nonempty β] (z : 0 < r) (f : p.full)
    (d : 0 ≤ v) (u : v ∈ upperBounds (nonFCMeans r)) :
    (Fintype.card β:ℝ)*((r:ℝ)+1) ≤ v*Fintype.card α := by
  obtain ⟨x,_⟩ := p.nonempty
  let _ : Nonempty α := ⟨x.1⟩
  have h : mean p.family r ∈ nonFCMeans r :=
    ⟨Node α ι,inferInstance,inferInstance,p.family,p.nonempty,p.linear _,p.uniform,
      p.failure z f,rfl⟩
  have y := u h
  rw [mean,p.count z,div_le_iff₀ (by exact_mod_cast card_pos.mpr p.nonempty)] at y
  have b := mul_le_mul_of_nonneg_left (show (#p.support:ℝ) ≤ Fintype.card α*
    (Fintype.card (Copies ι):ℝ) by exact_mod_cast p.support_count) d
  have e := y.trans b
  rw [Nat.cast_mul,mul_right_comm,← mul_assoc v] at e
  exact le_of_mul_le_mul_right e (by exact_mod_cast Fintype.card_pos (α:=Copies ι))

include p in
theorem Table.bound (z : 0 < r) (d : 0 ≤ v) (u : v ∈ upperBounds (nonFCMeans r)) :
    (Fintype.card β:ℝ)*((r:ℝ)+1) ≤ v*Fintype.card α := by
  cases isEmpty_or_nonempty β with
  | inl x =>
    rw [Fintype.card_eq_zero,Nat.cast_zero,zero_mul]
    exact mul_nonneg d (Nat.cast_nonneg _)
  | inr x =>
    by_contra! a
    let g := (Fintype.card β:ℝ)*((r:ℝ)+1) - v*Fintype.card α
    have b : 0 < g := sub_pos.mpr a
    obtain ⟨m,h⟩ := exists_nat_gt (v/g)
    have l : 0 < m := by exact_mod_cast lt_of_le_of_lt (div_nonneg d b.le) h
    let _ : Nonempty (Fin m) := ⟨⟨0,l⟩⟩
    have t := (p.copy m).bound_full z (p.copy_full m) d u
    unfold Enlarged at t
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_prod,Fintype.card_fin] at t
    push_cast at t
    have c := (div_lt_iff₀ b).mp h
    unfold g at c
    linarith only [t,c]


end Frankl.FiniteThreshold
