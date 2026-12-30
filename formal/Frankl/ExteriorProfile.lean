module

public import Frankl.ExteriorExtract
public import Mathlib.Logic.Equiv.Fintype

/-!
# Moving a prescribed frequency profile off a finite set
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

lemma variation (m : 2 ≤ #H) : ∃ i, 1 ≤ degree H i := by
  have d : ¬H ⊆ {∅} := by
    intro v
    have z := card_le_card v
    rw [card_singleton] at z
    omega
  obtain ⟨X,x,y⟩ := not_subset.mp d
  obtain ⟨i,h⟩ := ne_empty_iff_nonempty.mp (mt mem_singleton.mpr y)
  exact ⟨i,card_pos.mpr ⟨_,mem_filter.mpr ⟨x,h⟩⟩⟩

lemma Profile.pos (h : Profile α n t) (v : 2 ≤ n) : 1 ≤ t := by
  obtain ⟨F,_,f,d⟩ := h
  obtain ⟨i,g⟩ := variation (f.symm ▸ v)
  exact g.trans (d i)

lemma top_row (c : Joined H) (m : 2 ≤ #H) : ∃ U ∈ H, H ⊆ U.powerset ∧ U.Nonempty := by
  obtain ⟨U,u,h⟩ := exists_max_image H card (card_pos.mp (by omega))
  have a : H ⊆ U.powerset := by
    intro X x
    have z : U = U ∪ X := eq_of_subset_of_card_le subset_union_left (h _ (c _ u _ x))
    exact mem_powerset.mpr (union_eq_left.mp z.symm)
  refine ⟨U,u,a,?_⟩
  have s := card_le_card a
  rw [card_powerset] at s
  by_contra! v
  rw [v,card_empty,pow_zero] at s
  omega

lemma fresh_map [Infinite α] (S U : Finset α) : ∃ f : Equiv.Perm α, Disjoint S (U.map f.toEmbedding) := by
  obtain ⟨W,w,d⟩ := Infinite.exists_superset_card_eq S (#S + #U) (by omega)
  have h : #U = #(W \ S) := by rw [card_sdiff_of_subset w,d];omega
  let a := Finset.equivOfCardEq h
  let f := Equiv.extendSubtype (p:=fun x => x ∈ U) (q:=fun x => x ∈ W \ S) a
  refine ⟨f,disjoint_left.mpr fun i j m => ?_⟩
  obtain ⟨l,y,rfl⟩ := mem_map.mp m
  exact (mem_sdiff.mp (Equiv.extendSubtype_mem (p:=fun x => x ∈ U)
    (q:=fun x => x ∈ W \ S) a l y)).2 j

def relabel (f : Equiv.Perm α) (H : CubeFamily α) := H.image (Finset.map f.toEmbedding)

lemma relabel_degree (f : Equiv.Perm α) (H : CubeFamily α) (i : α) :
    degree (relabel f H) i = degree H (f.symm i) := by
  have u : (relabel f H).filter (i ∈ ·) = relabel f (H.filter (f.symm i ∈ ·)) := by
    ext X
    simp only [relabel,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨Y,y,rfl⟩,v⟩
      exact ⟨Y,⟨y,mem_map_equiv.mp v⟩,rfl⟩
    rintro ⟨Y,⟨y,v⟩,rfl⟩
    exact ⟨⟨Y,y,rfl⟩,mem_map_equiv.mpr v⟩
  unfold degree
  rw [u,relabel,card_image_of_injective _ (Finset.map_injective _)]



structure On (A : CubeFamily α) (V : Finset α) (n t : ℕ) : Prop where
  closed : Joined A
  fit : A ⊆ V.powerset
  top : V ∈ A
  live : V.Nonempty
  size : #A = n
  bound : ∀ i, degree A i ≤ t

theorem Profile.off [Infinite α] (p : Profile α n t) (b : 2 ≤ n) (S : Finset α) :
    ∃ V A, Disjoint S V ∧ On A V n t := by
  obtain ⟨H,c,h,l⟩ := p
  obtain ⟨U,u,f,x⟩ := top_row c (h.symm ▸ b)
  obtain ⟨r,d⟩ := fresh_map S U
  refine ⟨_,relabel r H,d,⟨?_,?_,mem_image_of_mem _ u,?_,?_,?_⟩⟩
  · intro X a Y v
    obtain ⟨T,j,rfl⟩ := mem_image.mp a
    obtain ⟨D,o,rfl⟩ := mem_image.mp v
    exact mem_image.mpr ⟨_,c _ j _ o,map_union ..⟩
  · intro X a
    obtain ⟨T,j,rfl⟩ := mem_image.mp a
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp (f j)))
  · exact map_nonempty.mpr x
  · rw [relabel,card_image_of_injective _ (Finset.map_injective _),h]
  intro i
  rw [relabel_degree]
  exact l _


end Frankl.Exterior
