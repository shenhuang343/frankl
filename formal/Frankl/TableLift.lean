module

public import Frankl.PaymentTable

/-!
# Removing coincident slots and repeated pairs by a finite covering
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  {r : ℕ} (p : Table r ι α β)

abbrev Copies (ι : Type) := ι → ZMod 3
abbrev Node (α ι : Type) := α × Copies ι × ℕ

variable {g h : Copies ι} {x z : Node α ι} {b b' : β}

def Table.pin (g : Copies ι) (i : ι) : Node α ι := (p.pt i,g+unitCode i,0)

lemma Table.pin_inj (g : Copies ι) : Function.Injective (p.pin g) := by
  intro i j e
  have a : g+unitCode i=g+unitCode j := congrArg (fun x => x.2.1) e
  exact unit_inj (add_left_cancel a)

def Table.edge (b : β) (g : Copies ι) : Finset (Node α ι) :=
  (univ.filter fun i => p.line i=b).image (p.pin g)

lemma Table.mem_edge : x ∈ p.edge b g ↔ ∃ i, p.line i=b ∧ p.pin g i=x := by
  simp [Table.edge]

lemma Table.edge_size (b : β) (g : Copies ι) : #(p.edge b g)=r+1 := by
  rw [Table.edge,card_image_of_injective _ (p.pin_inj g),p.size]

lemma Table.pair (d : x ≠ z) (a : x ∈ p.edge b g) (c : z ∈ p.edge b g)
    (v : x ∈ p.edge b' h) (w : z ∈ p.edge b' h) : b=b' ∧ g=h := by
  obtain ⟨i,hi,rfl⟩ := p.mem_edge.mp a
  obtain ⟨j,_,rfl⟩ := p.mem_edge.mp c
  obtain ⟨k,hk,f⟩ := p.mem_edge.mp v
  obtain ⟨l,_,t⟩ := p.mem_edge.mp w
  have u : g+unitCode i=h+unitCode k := congrArg (fun x => x.2.1) f.symm
  have v : g+unitCode j=h+unitCode l := congrArg (fun x => x.2.1) t.symm
  have e := congrArg₂ HSub.hSub u v
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub] at e
  obtain rfl := unit_unique (fun o => d (congrArg (p.pin g) o)) e
  exact ⟨hi.symm.trans hk,add_right_cancel u⟩

lemma Table.unique (z : 0 < r) (e : p.edge b g=p.edge b' h) : b=b' ∧ g=h := by
  have a : 1 < #(p.edge b g) := by rw [p.edge_size];omega
  obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp a
  exact p.pair d hx hy (e ▸ hx) (e ▸ hy)

variable [Fintype β]

def Table.family : CubeFamily (Node α ι) :=
  univ.image fun t : β × Copies ι => p.edge t.1 t.2

lemma Table.has (b : β) (g : Copies ι) :
    p.edge b g ∈ p.family := mem_image.mpr ⟨(b,g),mem_univ _,rfl⟩

lemma Table.origin {X : Finset (Node α ι)} (h : X ∈ p.family) :
    ∃ b g, p.edge b g=X := by
  obtain ⟨⟨b,g⟩,_,e⟩ := mem_image.mp h
  exact ⟨b,g,e⟩

lemma Table.count (z : 0 < r) :
    #p.family = Fintype.card β * Fintype.card (Copies ι) := by
  have u : Function.Injective fun t : β × Copies ι => p.edge t.1 t.2 :=
    fun _ _ h => Prod.ext (p.unique z h).1 (p.unique z h).2
  rw [Table.family,card_image_of_injective _ u,card_univ,Fintype.card_prod]

lemma Table.uniform : Uniform p.family r := by
  intro X x
  obtain ⟨b,g,rfl⟩ := p.origin x
  exact p.edge_size _ _

lemma Table.linear (V : Finset (Node α ι)) : SimpleLinks V p.family := by
  intro x _ z ez
  apply card_le_one.mpr
  intro X hx Y hy
  obtain ⟨u,v⟩ := mem_filter.mp hx
  obtain ⟨w,t⟩ := mem_filter.mp hy
  obtain ⟨X,hX,rfl⟩ := mem_image.mp u
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp w
  obtain ⟨hX,c⟩ := mem_filter.mp hX
  obtain ⟨hY,d⟩ := mem_filter.mp hY
  obtain ⟨b,g,rfl⟩ := p.origin hX
  obtain ⟨b',g',rfl⟩ := p.origin hY
  obtain ⟨rfl,rfl⟩ := p.pair (mem_erase.mp ez).1 (mem_of_mem_erase v) c (mem_of_mem_erase t) d
  rfl


end Frankl.FiniteThreshold
