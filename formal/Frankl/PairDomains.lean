module

public import Frankl.BalancedSteps

/-!
# Decomposition of the covered columns into free columns and pairs
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def Paired (P : CubeFamily α) (U : Finset α) :=
  ∀ i ∈ U, ∀ j, Mate P i j → j ∈ U

def twinsOf (V : Finset α) (P : CubeFamily α) := covered P \ free V P

def factor (V : Finset α) (P : CubeFamily α) := (2:ℤ)^#(free V P)

lemma self_iff : Mate P i i ↔ ({i} : Finset α) ∈ P := by simp [Mate]

lemma in_free (hi : i ∈ free V P) : Mate P i i :=
  self_iff.mpr (mem_filter.mp hi).2

lemma free_covered (V : Finset α) (P : CubeFamily α) : free V P ⊆ covered P :=
  fun _ hi => (in_free hi).first

lemma free_paired (d : Deletable P) (V : Finset α) : Paired P (free V P) := by
  intro i hi j m
  rwa [m.unique d (in_free hi)]

lemma Paired.remove (t : Paired P U) (a : Paired P W) : Paired P (U \ W) := by
  intro i hi j m
  obtain ⟨x,y⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨t i x j m,fun v => y (a j v i m.symm)⟩

lemma Paired.combine (t : Paired P U) (a : Paired P W) : Paired P (U ∪ W) := by
  intro i hi j m
  rcases mem_union.mp hi with h|h
  · exact mem_union_left _ (t _ h _ m)
  exact mem_union_right _ (a _ h _ m)

lemma pair_paired (d : Deletable P) (m : Mate P i j) : Paired P {i,j} := by
  intro k hk l a
  rcases mem_insert.mp hk with w|w
  · subst k
    exact (a.unique d m).symm ▸ mem_insert_of_mem (mem_singleton_self j)
  obtain rfl := mem_singleton.mp w
  rw [a.unique d m.symm]
  exact mem_insert_self ..

lemma covered_paired (P : CubeFamily α) : Paired P (covered P) :=
  fun _ _ _ m => m.symm.first

lemma twins_paired (d : Deletable P) (V : Finset α) : Paired P (twinsOf V P) :=
  (covered_paired P).remove (free_paired d V)

lemma twins_split (V : Finset α) (P : CubeFamily α) :
    twinsOf V P ∪ free V P = covered P := sdiff_union_of_subset (free_covered _ _)

lemma twins_disjoint (V : Finset α) (P : CubeFamily α) :
    Disjoint (twinsOf V P) (free V P) := disjoint_sdiff.symm

lemma twins_sub (V : Finset α) (P : CubeFamily α) : twinsOf V P ⊆ covered P := sdiff_subset

lemma twins_mem (m : Mate P i j) (e : i ≠ j) (V : Finset α) : i ∈ twinsOf V P :=
  mem_sdiff.mpr ⟨m.first, fun x => (m.2.resolve_left e).1 (mem_filter.mp x).2⟩

lemma twin_ne (h : Eligible V P) (m : Mate P i j) (u : i ∈ twinsOf V P) : i ≠ j := by
  rintro rfl
  exact (mem_sdiff.mp u).2 (mem_filter.mpr ⟨covered_sub h.fit m.first,self_iff.mp m⟩)

lemma pick_pair (h : Eligible V P) (a : Paired P U) (b : U ⊆ twinsOf V P) (v : U.Nonempty) :
    ∃ i j, Mate P i j ∧ i ≠ j ∧ ({i,j} : Finset α) ⊆ U := by
  obtain ⟨i,u⟩ := v
  obtain ⟨j,_,m⟩ := h.criterion.1.choose_mate ((twins_sub V P) (b u))
  exact ⟨i,j,m,twin_ne h m (b u),
    insert_subset_iff.mpr ⟨u,singleton_subset_iff.mpr (a i u j m)⟩⟩

lemma pair_trace (d : Deletable P) (m : Mate P i j) (y : Y ∈ P) (s : Y ⊆ covered P) :
    Y ∩ {i,j} = ∅ ∨ Y ∩ {i,j} = {i,j} := by
  by_cases u : i ∈ Y
  · exact Or.inr (inter_eq_right.mpr
      (insert_subset_iff.mpr ⟨u,singleton_subset_iff.mpr (m.implication d y s u)⟩))
  have v : j ∉ Y := fun x => u (m.symm.implication d y s x)
  exact Or.inl (disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun k x z =>
    (mem_insert.mp z).elim (fun e => u (e ▸ x)) (fun w => v (mem_singleton.mp w ▸ x))))

lemma twins_even (h : Eligible V P) (a : Paired P U) (b : U ⊆ twinsOf V P) :
    2*(#U/2) = #U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with w|w
    · simp [w]
    obtain ⟨i,j,m,e,u⟩ := pick_pair h a b w
    have k := card_sdiff_add_card_eq_card u
    rw [card_pair e] at k
    have p : U \ {i,j} ⊂ U := ssubset_iff_of_subset sdiff_subset |>.mpr
      ⟨i,u (mem_insert_self ..),fun z => (mem_sdiff.mp z).2 (mem_insert_self ..)⟩
    have g := ih _ p (a.remove (pair_paired h.criterion.1 m)) (sdiff_subset.trans b)
    omega


end Frankl.NeutralFC
