module

public import Frankl.NearRealize

/-!
# Recovering the size and the four frequencies from the table
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}
variable {I : Plan n} {a b : Entry n} {f : Fin n ↪ α} {N : ℕ}

omit [DecidableEq α] in
lemma external (v : Disjoint (points f) (points e)) (a : Entry n) :
    Disjoint (a.2.map f) (points e) := v.mono_left (map_subset_map.mpr (subset_univ _))

lemma piece_inj (v : Disjoint (points f) (points e)) (a : Entry n) :
    Function.Injective (fun T : Row => a.2.map f ∪ T.map e) := by
  intro T D h
  have w := external v a
  change a.2.map f ∪ T.map e = a.2.map f ∪ D.map e at h
  exact Finset.map_injective e (by rw [← inner w T,h,inner w D])

lemma Example.disjoint (r : Example I N) (v : Disjoint (points f) (points e)) :
    (I : Set (Entry n)).PairwiseDisjoint (piece e f) := by
  intro a x b y d
  refine disjoint_left.mpr fun X u w => ?_
  obtain ⟨T,_,rfl⟩ := mem_piece.mp u
  obtain ⟨D,_,h⟩ := mem_piece.mp w
  have z : b.2.map f = a.2.map f := by
    rw [← outer (external v b) D,h,outer (external v a) T]
  exact d (r.fits.2.2 a x b y (Finset.map_injective f z.symm))

lemma Example.size (r : Example I N) (v : Disjoint (points f) (points e)) :
    #(realization e f I) = N := by
  rw [realization,card_biUnion (r.disjoint v),← r.sums.1]
  exact sum_congr rfl fun a _ => card_image_of_injective _ (piece_inj v a)

lemma piece_count (v : Disjoint (points f) (points e)) (a : Entry n) (j : Fin 4) :
    (∑ X ∈ piece e f a, if e j ∈ X then 1 else 0) =
      #((value a.1).filter (j ∈ ·)) := by
  have d : e j ∉ a.2.map f := disjoint_right.mp (external v a) (mem_points e j)
  rw [piece,sum_image (piece_inj v a).injOn]
  simp only [mem_union,d,false_or,mem_map',sum_boole,Nat.cast_id]

lemma Example.half (r : Example I N) (v : Disjoint (points f) (points e)) (j : Fin 4) :
    2*#((realization e f I).filter (e j ∈ ·))+1 = N := by
  rw [card_filter,realization,sum_biUnion (r.disjoint v)]
  simp_rw [piece_count v]
  exact r.sums.2 j


end Frankl.NearOverlap
