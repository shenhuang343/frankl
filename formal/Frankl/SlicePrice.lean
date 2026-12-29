module

public import Frankl.PackedPrice

/-!
# Reading the prices on one row and one point
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι α β σ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β] {r : ℕ}
  (p : LocalRows r ι α β σ)
variable {T : Type} {c q : T → ℝ} {v : ℝ} {l : ι → T}

lemma LocalRows.slice_price (x : β) (i : {i // p.line i=x}) :
    FactorCosts.price (fun j : {i // p.line i=x} => p.w (p.slot j.val))
      ((p.menu i.val).subtype (fun j => p.line j=x)) =
    FactorCosts.price (p.w ∘ p.slot) (p.menu i.val) := by
  let S := (p.menu i.val).subtype (fun j => p.line j=x)
  have h : S.image Subtype.val=p.menu i.val := by
    ext j
    constructor
    · intro a
      obtain ⟨t,b,rfl⟩ := mem_image.mp a
      exact mem_subtype.mp b
    intro a
    have m := ((p.choice i.val).2.2 j a).1.trans i.property
    exact mem_image.mpr ⟨⟨j,m⟩,mem_subtype.mpr a,rfl⟩
  have t := copy_price (y:=fun j : {i // p.line i=x} => p.w (p.slot j.val))
    (S:=S) (z:=p.w ∘ p.slot) Subtype.val_injective.injOn (fun _ _ => rfl)
  rw [h] at t
  exact t.symm

noncomputable def LocalRows.slice (x : β)
    (h : ∀ i ∈ p.live, p.cost i ≤ c (l i)) : LabelRow r c where
  slots := {i // p.line i=x}
  size := by rw [Fintype.card_subtype,p.size]
  live := p.live.subtype (fun j => p.line j=x)
  w := fun j => p.w (p.slot j.val)
  pos := fun _ => p.pos _
  menu := fun i => (p.menu i.val).subtype (fun j => p.line j=x)
  choice := by
    intro i
    obtain ⟨⟨j,g⟩,s,d⟩ := p.choice i.val
    refine ⟨⟨⟨j,(d j g).1.trans i.property⟩,mem_subtype.mpr g⟩,?_⟩
    intro u a
    have m := mem_subtype.mp a
    exact mem_erase.mpr ⟨fun e => (d u.val m).2 (congrArg Subtype.val e),
      mem_subtype.mpr (s m)⟩
  label := fun i => l i.val
  paid := by
    intro i m
    rw [p.slice_price]
    exact h i.val (mem_subtype.mp m)

lemma LocalRows.row_score (a : Prices r c q v)
    (h : ∀ i ∈ p.live, p.cost i ≤ c (l i)) (x : β) :
    (r:ℝ)+1 ≤ ∑ i ∈ p.live with p.line i=x, q (l i) := by
  refine le_trans (a.2.1 (p.slice x h)) (le_of_eq ?_)
  let S := p.live.subtype (fun i => p.line i=x)
  change (∑ j : ↥S, q (l j.val.val)) = _
  rw [sum_coe_sort S (fun j => q (l j.val))]
  exact sum_subtype_eq_sum_filter (fun i => q (l i))

lemma LocalRows.point_score (a : Prices r c q v)
    (u : ∀ x, (∑ i ∈ p.live with p.pt i=x, c (l i)) < 1) (x : α) :
    (∑ i ∈ p.live with p.pt i=x, q (l i)) ≤ v := by
  let S := p.live.filter fun i => p.pt i=x
  let b : Basket T := { slots := ↥S, draw := fun i => l i.val }
  have e (g : T → ℝ) : b.total g = ∑ i ∈ S, g (l i) := sum_coe_sort S (fun i => g (l i))
  exact (e q).symm.le.trans (a.2.2 ⟨b,(e c).trans_lt (u x)⟩)


theorem limits_of_price (a : Prices r c q v) : Limits r c v := by
  rintro ι α β σ _ _ _ _ _ _ _ _ _ p ⟨l,h,u⟩
  have y := sum_le_sum (s:=univ) fun x _ => p.row_score a h x
  have z := sum_le_sum (s:=univ) fun x _ => p.point_score a u x
  rw [sum_fiberwise_of_maps_to (g:=p.line) (fun i _ => mem_univ _) (fun i => q (l i)),
      sum_const,card_univ,nsmul_eq_mul] at y
  rw [sum_fiberwise_of_maps_to (g:=p.pt) (fun i _ => mem_univ _) (fun i => q (l i)),
      sum_const,card_univ,nsmul_eq_mul,mul_comm] at z
  exact y.trans z

theorem price_iff [DecidableEq T] (h : ∀ t, 0 ≤ c t) (u : ∀ t, c t < 1) :
    Limits r c v ↔ ∃ q, Prices r c q v :=
  ⟨fun b => price_exists b h u, fun ⟨_,a⟩ => limits_of_price a⟩

end Frankl.FiniteThreshold
