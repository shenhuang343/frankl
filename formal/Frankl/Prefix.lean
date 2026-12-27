module

public import Frankl.Arrows

/-!
# Prefix shadows as events on the same ambient cube

U is the set of unused coordinates in the query. In applications U
contains the prefix and the omitted point. It may additionally contain
the current section coordinate. This representation allows comparison
without multiplying two different density denominators.
-/

@[expose] public section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {D E : CubeFamily α}
variable {I P Q U X y : Finset α} {i j : α}

def cylinder (I : Finset α) (D : CubeFamily α) (P U : Finset α) (j : α) :=
  I.powerset.filter fun y => ∃ Z ∈ D, P ⊆ Z ∧ j ∉ Z ∧ y ⊆ Z ∪ U

theorem mem_cylinder :
    y ∈ cylinder I D P U j ↔ y ⊆ I ∧ ∃ Z ∈ D, P ⊆ Z ∧ j ∉ Z ∧ y ⊆ Z ∪ U := by
  simp only [cylinder,mem_filter,mem_powerset]

theorem cylinder_ideal (I : Finset α) (D : CubeFamily α) (P U : Finset α) (j : α) :
    IsIdeal I (cylinder I D P U j) := by
  intro x hx
  obtain ⟨xi,z,hz,p,n,t⟩ := mem_cylinder.mp hx
  exact ⟨xi,fun y hy => mem_cylinder.mpr ⟨hy.trans xi,z,hz,p,n,hy.trans t⟩⟩

/-- Each assignment to the ignored coordinates contributes equally. -/
theorem cylinder_size (I : Finset α) (D : CubeFamily α) (P : Finset α)
    (j : α) (small : U ⊆ I) :
    #(cylinder I D P U j) = 2^#U * #(cylinder (I \ U) D P U j) := by
  let T := U.powerset ×ˢ cylinder (I \ U) D P U j
  let join (p : Finset α × Finset α) := p.1 ∪ p.2
  have shape (p) (hp : p ∈ T) : p.1 ⊆ U ∧ p.2 ⊆ I \ U :=
    ⟨mem_powerset.mp (mem_product.mp hp).1,(mem_cylinder.mp (mem_product.mp hp).2).1⟩
  have undo (p) (hp : p ∈ T) : join p ∩ U = p.1 ∧ join p \ U = p.2 := by
    obtain ⟨a,b⟩ := shape p hp
    constructor <;> ext x <;> simp only [join,mem_inter,mem_union,mem_sdiff] <;>
      have u : x ∈ p.1 → x ∈ U := fun h => a h
    all_goals
      have v : x ∈ p.2 → x ∉ U := fun h => (mem_sdiff.mp (b h)).2
      tauto
  have inj : Set.InjOn join (↑T : Set (Finset α × Finset α)) := by
    intro p hp q hq e
    have a := undo p hp
    rw [e] at a
    exact Prod.ext (a.1.symm.trans (undo q hq).1) (a.2.symm.trans (undo q hq).2)
  have eq : cylinder I D P U j = T.image join := by
    ext x
    rw [mem_cylinder,mem_image]
    constructor
    · rintro ⟨xi,z,hz,p,n,t⟩
      refine ⟨(x ∩ U,x \ U),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_cylinder.mpr ⟨?_,z,hz,p,n,sdiff_subset.trans t⟩⟩,?_⟩
      · exact fun w a => mem_sdiff.mpr ⟨xi (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩
      · exact (union_comm _ _).trans (sdiff_union_inter _ _)
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨a,b⟩ := shape q hq
      obtain ⟨_,z,hz,p,n,t⟩ := mem_cylinder.mp (mem_product.mp hq).2
      exact ⟨union_subset (a.trans small) (b.trans sdiff_subset),
        z,hz,p,n,union_subset (a.trans subset_union_right) t⟩
  rw [eq,card_image_of_injOn inj,show #T = _ from card_product _ _,card_powerset]

/-- Every later shadow with the same omitted coordinate is contained
in the released zero face, even if there are intervening coordinates. -/
theorem later_cylinder (I : Finset α) (D : CubeFamily α) (i j : α) (p : P ⊆ Q) :
    cylinder I D Q (insert j Q) j ⊆ cylinder I D P (insert i (insert j P)) j := by
  intro x hx
  obtain ⟨xi,z,hz,q,n,t⟩ := mem_cylinder.mp hx
  refine mem_cylinder.mpr ⟨xi,z,hz,p.trans q,n,?_⟩
  intro w hw
  rcases mem_union.mp (t hw) with a|a
  · exact mem_union_left _ a
  rcases mem_insert.mp a with e|u
  · exact mem_union_right _ (mem_insert_of_mem (mem_insert.mpr (Or.inl e)))
  exact mem_union_left _ (q u)

/-- E is an ideal above P in the i-zero section, written with prefix
coordinates retained. The shadow on the right uses the whole family D. -/
theorem generator_free_iff (h : Closed D) (down : ∀ Z ∈ D, P ⊆ Z → Z ⊆ X → Z ∈ E)
    (full : X ∈ D) (row : X ⊆ I) (p : P ⊆ X)
    (miss : i ∉ X) (hy : y ∈ gens E X) (zero : j ∉ y) :
    j ∉ X ↔ y ∈ cylinder I D P (insert i (insert j P)) j := by
  obtain ⟨sub,least⟩ := mem_gens.mp hy
  constructor
  · intro n
    exact mem_cylinder.mpr ⟨sub.trans row,X,full,p,n,sub.trans subset_union_left⟩
  intro cy
  obtain ⟨_,z,hz,q,n,t⟩ := mem_cylinder.mp cy
  have part : y ⊆ z := by
    intro w hw
    rcases mem_union.mp (t hw) with a|a
    · exact a
    rcases mem_insert.mp a with e|u
    · subst w
      exact False.elim (miss (sub hw))
    rcases mem_insert.mp u with e|u
    · subst w
      exact False.elim (zero hw)
    exact q u
  have inter := down _ (h X full z hz) (subset_inter p q) inter_subset_left
  exact fun jx => n (mem_inter.mp (least _ inter (subset_inter sub part) jx)).2

end Frankl
