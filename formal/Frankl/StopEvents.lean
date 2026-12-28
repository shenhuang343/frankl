module

public import Frankl.BoundarySum

/-!
# The events obtained from the upper shadows at a stop

Complementation puts the shadow in the complement of the increasing
event on the opposite face. On a generator, stability identifies that
event using the largest disjoint row.
-/

@[expose] public section
noncomputable section
namespace Frankl.StopEvents
open Finset LocalWeights SixTail StoppedFibre RankBoundary

variable {α : Type*} [DecidableEq α] {P H : CubeFamily α}
variable {V X Y y : Finset α} {j : α}

def dual (V : Finset α) (H : CubeFamily α) := H.image (fun X => V \ X)

def avoid (V : Finset α) (P H : CubeFamily α) (j : α) :=
  (V.erase j).powerset.filter fun y => ¬ ∃ X ∈ P ∪ H, j ∈ X ∧ Disjoint y X

lemma dual_inj (h : H ⊆ V.powerset) :
    Set.InjOn (fun X => V \ X) (↑H : Set (Finset α)) := by
  intro X x Y z e
  have t := congrArg (fun Z => V \ Z) e
  simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (h x)),
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp (h z))] using t

lemma dual_cube (V : Finset α) (H : CubeFamily α) : dual V H ⊆ V.powerset := by
  intro Z z
  obtain ⟨_,_,rfl⟩ := mem_image.mp z
  exact mem_powerset.mpr sdiff_subset

lemma dual_closed (V : Finset α) (h : Joined H) : Closed (dual V H) := by
  intro D d E e
  obtain ⟨X,x,rfl⟩ := mem_image.mp d
  obtain ⟨Y,y,rfl⟩ := mem_image.mp e
  exact mem_image.mpr ⟨X ∪ Y,h X x Y y,sdiff_union_distrib ..⟩

lemma rising (V : Finset α) (P H : CubeFamily α) (j : α) :
    Rising (V.erase j) (avoid V P H j) := by
  intro y hy i hi
  obtain ⟨a,b⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset_iff.mpr ⟨hi,mem_powerset.mp a⟩),?_⟩
  rintro ⟨X,x,t,d⟩
  exact b ⟨X,x,t,(disjoint_insert_left.mp d).2⟩

theorem opposite (V : Finset α) (P H : CubeFamily α) (j : α) :
    #(upper P V j) ≤ #((V.erase j).powerset \ avoid V P H j) := by
  refine card_le_card_of_injOn (fun Y => V \ Y) ?_ (dual_inj (filter_subset _ _))
  intro Y hy
  obtain ⟨_,X,hx,jx,sub⟩ := mem_filter.mp hy
  have a : V \ Y ⊆ V.erase j :=
    subset_erase.mpr ⟨sdiff_subset,fun u => (mem_sdiff.mp u).2 (sub jx)⟩
  have d : Disjoint (V \ Y) X :=
    disjoint_left.mpr fun _ b x => (mem_sdiff.mp b).2 (sub x)
  exact mem_sdiff.mpr ⟨mem_powerset.mpr a,fun t =>
    (mem_filter.mp t).2 ⟨X,mem_union_left _ hx,jx,d⟩⟩

theorem small (s : Stops P V) (H : CubeFamily α) : Classes.Small V (avoid V P H) := by
  intro j hj
  have u : avoid V P H j ⊆ (V.erase j).powerset := filter_subset _ _
  refine ⟨u,rising V P H j,?_⟩
  have b := card_sdiff_add_card_eq_card u
  rw [card_powerset] at b
  have t := s j hj
  rw [← card_erase_add_one hj, pow_succ] at t
  have := opposite V P H j
  omega

lemma interpreted (h : H ⊆ V.powerset) (x : X ∈ H)
    (g : y ∈ gens (dual V H) (V \ X)) : Generates H y X := by
  obtain ⟨inc,cl⟩ := mem_gens.mp g
  obtain ⟨yv,d⟩ := subset_sdiff.mp inc
  refine ⟨x,d,?_⟩
  intro Y hy dy
  have a : V \ X ⊆ V \ Y :=
    cl _ (mem_image_of_mem _ hy) (subset_sdiff.mpr ⟨yv,dy⟩)
  have t := sdiff_subset_sdiff_right V a
  rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (h x)),
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp (h hy))] at t

theorem records (h : H ⊆ V.powerset) (st : Stable P H) :
    Classes.Matches V (dual V H) (avoid V P H) := by
  intro j hj Z z y g
  obtain ⟨X,x,rfl⟩ := mem_image.mp z
  have w := witness (i:=j) st (interpreted h x g)
  have yv : y ⊆ V := (mem_gens.mp g).1.trans sdiff_subset
  constructor
  · intro t
    obtain ⟨a,b⟩ := mem_filter.mp t
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj,fun u => b (w.mp u)⟩,
      (subset_erase.mp (mem_powerset.mp a)).2⟩
  intro t
  obtain ⟨a,b⟩ := mem_sdiff.mp t
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_erase.mpr ⟨yv,b⟩),
    fun u => (mem_sdiff.mp a).2 (w.mpr u)⟩

end Frankl.StopEvents
