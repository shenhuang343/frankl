module

public import Frankl.TableLift

/-!
# Transferring strict inequalities to the actual linear system
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]
  {r : ℕ} (p : Table r ι α β)

noncomputable def Table.weight (x : Node α ι) := p.w x.1

lemma Table.offer (g : Copies ι) (i : ι) :
    DegreeBound.rate p.weight ((p.edge (p.line i) g).erase (p.pin g i)) ≤ p.fee i := by
  let S := (p.menu i).image (p.pin g)
  have a : S ⊆ (p.edge (p.line i) g).erase (p.pin g i) := by
    intro x h
    obtain ⟨j,w,rfl⟩ := mem_image.mp h
    obtain ⟨b,c⟩ := (p.choice i).2.2 j w
    exact mem_erase.mpr ⟨fun e => c (p.pin_inj g e),p.mem_edge.mpr ⟨j,b,rfl⟩⟩
  have n : S.Nonempty := (p.choice i).1.image _
  have m := (optimal p.weight (n.mono a)).2.2 S a n
  exact m.trans_eq (copy_price (p.pin_inj g).injOn (fun _ _ => rfl))

variable [Fintype β]

def Table.starAt (g : Copies ι) (i : ι) :=
  p.edge (p.line i) (g-unitCode i)

omit [Fintype β] in
lemma Table.star_inj (g : Copies ι) (z : 0 < r) :
    Function.Injective (p.starAt g) := by
  intro i j e
  exact unit_inj (sub_right_inj.mp (p.unique z e).2)

lemma Table.star_image (x : α) (g : Copies ι) :
    p.family.filter ((x,g,0) ∈ ·) =
      (univ.filter (fun i => p.pt i=x)).image (p.starAt g) := by
  ext X
  constructor
  · intro t
    obtain ⟨a,b⟩ := mem_filter.mp t
    obtain ⟨e,h,rfl⟩ := p.origin a
    obtain ⟨i,rfl,m⟩ := p.mem_edge.mp b
    have l : h+unitCode i=g := congrArg (fun x => x.2.1) m
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst m⟩,
      by rw [Table.starAt,← l,add_sub_cancel_right]⟩
  intro t
  obtain ⟨i,a,rfl⟩ := mem_image.mp t
  exact mem_filter.mpr ⟨p.has ..,p.mem_edge.mpr ⟨i,rfl,
    by simp [Table.pin,(mem_filter.mp a).2]⟩⟩

lemma Table.affordable (z : 0 < r) (f : p.full) (x : α) (g : Copies ι) :
    (∑ X ∈ p.family with (x,g,0) ∈ X,
      DegreeBound.rate p.weight (X.erase (x,g,0))) < p.weight (x,g,0) := by
  have b := p.cheap x
  rw [show p.live = univ from f] at b
  rw [p.star_image,sum_image (p.star_inj g z).injOn]
  refine lt_of_le_of_lt (sum_le_sum ?_) b
  intro i h
  have t := p.offer (g-unitCode i) i
  rw [show p.pin (g-unitCode i) i = (x,g,0) by simp [Table.pin,(mem_filter.mp h).2]] at t
  exact t

def Table.support := p.family.biUnion id

lemma Table.used {x : Node α ι} (v : x ∈ p.support) : x.2.2=0 := by
  obtain ⟨X,f,h⟩ := mem_biUnion.mp v
  obtain ⟨b,g,rfl⟩ := p.origin f
  obtain ⟨i,_,rfl⟩ := p.mem_edge.mp h
  rfl

lemma Table.nonempty [Nonempty β] : p.support.Nonempty := by
  obtain ⟨b⟩ := ‹Nonempty β›
  have e : 0 < #(p.edge b 0) := by rw [p.edge_size];omega
  obtain ⟨x,h⟩ := card_pos.mp e
  exact ⟨x,mem_biUnion.mpr ⟨_,p.has b 0,h⟩⟩

theorem Table.failure [Nonempty β] (z : 0 < r) (f : p.full) : ¬FC p.support p.family := by
  have v : p.family ⊆ p.support.powerset :=
    fun X x => mem_powerset.mpr fun i hi => mem_biUnion.mpr ⟨X,x,hi⟩
  obtain ⟨x,_⟩ := p.nonempty
  let _ : Nonempty α := ⟨x.1⟩
  apply strict_failure (y:=p.weight) v p.nonempty p.uniform z (fun j _ => p.pos _)
  rintro ⟨i,g,n⟩ h
  have b : n=0 := p.used h
  subst n
  exact p.affordable z f i g


end Frankl.FiniteThreshold
