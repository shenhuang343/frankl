module

public import Frankl.WeightedCuts

/-!
# Complementary prescribed rows occupy space outside each cut
-/

@[expose] public section
namespace Frankl.DenseFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def col (P : CubeFamily α) (i : α) := P.filter (i ∈ ·)

lemma col_size (p : P ⊆ V.powerset) (i : α) :
    #(col P i) + #(P ∩ (V.erase i).powerset) = #P := by
  have e : P ∩ (V.erase i).powerset = P.filter (i ∉ ·) := by
    ext X
    rw [mem_inter,mem_powerset,mem_filter]
    exact and_congr_right fun x => by
      exact ⟨fun d h => notMem_erase i V (d h),fun h j v =>
        mem_erase.mpr ⟨fun g => h (g ▸ v),mem_powerset.mp (p x) v⟩⟩
  rw [e]
  exact card_filter_add_card_filter_not (s:=P) (fun X => i ∈ X)

lemma opposite (a : A ⊆ avoid V P ∅ i)
    (x : X ∈ col P i) :
    V \ X ∈ (V.erase i).powerset \ A := by
  obtain ⟨b,c⟩ := mem_filter.mp x
  refine mem_sdiff.mpr ⟨mem_powerset.mpr ?_,fun h => (mem_filter.mp (a h)).2
    ⟨X,mem_union_left _ b,c,sdiff_disjoint⟩⟩
  exact fun j g => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp g).2 (e.symm ▸ c),(mem_sdiff.mp g).1⟩

lemma col_room (p : P ⊆ V.powerset) (a : A ⊆ avoid V P ∅ i) :
    (#(col P i):ℝ) ≤ (2:ℝ)^#(V.erase i) - #A := by
  rw [← counts (a.trans (filter_subset ..))]
  have g : Set.InjOn (fun X => V \ X) (↑(col P i) : Set (Finset α)) :=
    dual_inj ((filter_subset ..).trans p)
  exact_mod_cast card_le_card_of_injOn (fun X => V \ X)
    (fun _ x => opposite a x) g

def cross (V : Finset α) (P : CubeFamily α) (i j : α) :=
  col P i ∩ (V.erase j).powerset

lemma one_row (p : P ⊆ V.powerset) (i j : α) :
    #(col P i) ≤ #(cross V P i j) + #(col P j) := by
  have b : col P i ⊆ cross V P i j ∪ col P j := by
    intro X x
    have u := (mem_filter.mp x).1
    by_cases v : j ∈ X
    · exact mem_union_right _ (mem_filter.mpr ⟨u,v⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨x,mem_powerset.mpr
      (fun k t => mem_erase.mpr ⟨fun e => v (e ▸ t),mem_powerset.mp (p u) t⟩)⟩)
  exact (card_le_card b).trans (card_union_le ..)

lemma two_rows (p : P ⊆ V.powerset) (i j : α) :
    #P = #(P ∩ ((V.erase i).erase j).powerset) + #(cross V P i j) + #(col P j) := by
  have v := col_size (P:=P ∩ (V.erase j).powerset) inter_subset_right i
  have e : col (P ∩ (V.erase j).powerset) i = cross V P i j := by
    ext X
    simp [col,cross,and_left_comm,and_comm]
  have s : P ∩ (V.erase j).powerset ∩ ((V.erase j).erase i).powerset =
      P ∩ ((V.erase i).erase j).powerset := by
    conv_rhs => rw [erase_right_comm]
    rw [inter_assoc,inter_eq_right.mpr
      (show ((V.erase j).erase i).powerset ⊆ (V.erase j).powerset from
        powerset_mono.mpr (erase_subset ..))]
  rw [e,s] at v
  have u := col_size p j
  omega


lemma cross_room (p : P ⊆ V.powerset) (a : A ⊆ avoid V P ∅ i) (hj : j ∈ V.erase i) :
    2*(#(cross V P i j):ℝ) + mark j A ≤ (2:ℝ)^#(V.erase i) - #A := by
  let S := (V.erase i).powerset
  have c : col A j ⊆ col S j := by
    intro X x
    obtain ⟨u,v⟩ := mem_filter.mp x
    exact mem_filter.mpr ⟨(mem_filter.mp (a u)).1,v⟩
  have d : #(cross V P i j) ≤ #(col S j \ col A j) := by
    refine card_le_card_of_injOn (fun X => V \ X) ?_
      (dual_inj (inter_subset_left.trans ((filter_subset ..).trans p)))
    intro X x
    obtain ⟨u,v⟩ := mem_inter.mp x
    have g := mem_sdiff.mp (opposite a u)
    have e : j ∈ V \ X := mem_sdiff.mpr ⟨mem_of_mem_erase hj,fun y =>
      notMem_erase j V (mem_powerset.mp v y)⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨g.1,e⟩,fun y => g.2 (mem_filter.mp y).1⟩
  have z := d.trans_eq (card_sdiff_of_subset c)
  have w := card_le_card c
  have t : (#(cross V P i j):ℝ) + #(col A j) ≤ #(col S j) := by
    exact_mod_cast (show #(cross V P i j) + #(col A j) ≤ #(col S j) by omega)
  have b := cube_mark hj
  rw [mark_eq,card_powerset] at b
  push_cast at b
  unfold S col at t
  rw [mark_eq]
  linarith only [t,b]

end Frankl.DenseFC
