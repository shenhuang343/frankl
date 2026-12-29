module

public import Frankl.BoxExtension

/-!
# Independent choices of weights within each row
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure LocalRows (r : ℕ) (ι α β σ : Type) [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [DecidableEq β] where
  pt : ι → α
  line : ι → β
  live : Finset ι
  slot : ι → σ
  w : σ → ℝ
  pos : ∀ x, 0 < w x
  menu : ι → Finset ι
  size : ∀ y, #(univ.filter fun i => line i=y) = r+1
  choice : ∀ i, (menu i).Nonempty ∧ menu i ⊆ live ∧
    ∀ j ∈ menu i, line j=line i ∧ j ≠ i
  cheap : ∀ x, (∑ i ∈ live with pt i = x,
    FactorCosts.price (w ∘ slot) (menu i)/w (slot i)) < 1

variable {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β] [Fintype σ] [DecidableEq σ] {r : ℕ}
  (p : LocalRows r ι α β σ) (a : ℕ)

noncomputable def LocalRows.cost (i : ι) :=
  FactorCosts.price (p.w ∘ p.slot) (p.menu i)/p.w (p.slot i)

omit [Fintype σ] [DecidableEq σ] in
lemma LocalRows.cost_nonneg (i : ι) : 0 ≤ p.cost i :=
  div_nonneg (price_nonneg (fun _ => (p.pos _).le) _) (p.pos _).le

def LocalRows.pin (j : ι × Box σ a) := (p.pt j.1,next (p.slot j.1) j.2)

def LocalRows.row (j : ι × Box σ a) := (p.line j.1,j.2)

def LocalRows.take (j : ι × Box σ a) := (p.menu j.1).image fun i => (i,j.2)

def LocalRows.used := univ.filter fun j : ι × Box σ a => j.1 ∈ p.live

noncomputable def LocalRows.val (x : α × Box σ (a+1)) := layer p.w x.2

lemma LocalRows.row_card (x : β × Box σ a) :
    #(univ.filter fun j => p.row a j=x) = r+1 := by
  have e : (univ.filter fun j => p.row a j=x) =
      (univ.filter fun i => p.line i=x.1).image (fun i => (i,x.2)) := by
    ext j
    simp [row,Prod.ext_iff]
    exact fun _ => eq_comm
  rw [e,card_image_of_injective _ (fun i k e => congrArg Prod.fst e),p.size]

lemma LocalRows.pin_inj (x : α × Box σ (a+1)) :
    Set.InjOn Prod.fst (↑((p.used a).filter fun j => p.pin a j=x)
      : Set (ι × Box σ a)) := by
  rintro ⟨i,g⟩ u ⟨j,h⟩ v (e : i=j)
  subst j
  have t := (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm
  exact Prod.ext rfl (next_injective (p.slot i) (congrArg Prod.snd t))

lemma LocalRows.price_eq (j : ι × Box σ a) :
    FactorCosts.price (p.val a ∘ p.pin a) (p.take a j) =
    p.val a (p.pin a j)*p.cost j.1 := by
  have t : FactorCosts.price (p.val a ∘ p.pin a) (p.take a j) =
      FactorCosts.price (fun k => layer p.w j.2*p.w (p.slot k)) (p.menu j.1) :=
    copy_price (fun i _ k _ e => congrArg Prod.fst e) fun i _ => layer_next _ _ _
  rw [t,show p.val a (p.pin a j) = layer p.w j.2*p.w (p.slot j.1) from layer_next _ _ _,
    cost,mul_assoc,mul_div_cancel₀ _ (p.pos _).ne',FactorCosts.price,FactorCosts.price,
    ←mul_sum,←mul_div_assoc]
  rfl

end Frankl.FiniteThreshold
