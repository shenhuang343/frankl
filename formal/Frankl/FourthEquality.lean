module

public import Frankl.FourthDensity

/-!
# The internal density gap above a quarter
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma must_empty (f : FC V H) (c : Joined H) (r : AtMostHalf V H) : ∅ ∈ H := by
  by_contra e
  obtain ⟨i,hi,w⟩ := f _ (FinerFC.empty_joined c) (subset_insert ..)
  rw [FinerFC.same_count,card_insert_of_notMem e] at w
  have := r _ hi
  omega

lemma dense_clean (k : QuarterFC.Dense V (H ∩ V.powerset)) (c : Joined H)
    (r : AtMostHalf V H) (z : NoSmall V H) : False := by
  have n := k.size
  have t (i) (hi : i ∈ V) : 0 < price V (H ∩ V.powerset) i :=
    lt_of_lt_of_le (by norm_num) (k.price hi)
  have p (j) (hj : j ∈ V) := (t _ hj).le
  have f (X) (x : X ∈ atoms (H ∩ V.powerset)) : 3 ≤ #X := by
    obtain ⟨y,h,_⟩ := mem_atoms.mp x
    exact z X (mem_inter.mp y).1 (mem_powerset.mp (mem_inter.mp y).2) h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #V by omega)
  have a : FC V H := subfamily (complete k) (Subset.rfl : V ⊆ V) inter_subset_left
  have q := minimum_margin inter_subset_right inter_subset_left c (must_empty a c r)
    p (all_faces k) hi le_rfl f
  norm_num at q
  linarith only [q,t i hi,r.score_le p]

lemma no_clean (n : 2 ≤ #V) (d : Above V H) (c : Joined H) (r : AtMostHalf V H)
    (z : NoSmall V H) : False := by
  obtain ⟨W,w,y,a|a⟩ := minimal n d
  · exact TripleFC.no_clean y a c (r.mono w) (fun X x h => z X x (h.trans w))
  exact dense_clean a c (r.mono w) (fun X x h => z X x (h.trans w))

lemma no_clean_large (n : 7 ≤ #V) (d : 2^#V ≤ 4*#(H ∩ V.powerset))
    (c : Joined H) (r : AtMostHalf V H) (z : NoSmall V H) : False := by
  refine dense_clean ⟨inter_subset_right,n,d,?_⟩ c r z
  intro W w y _
  rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr w)]
  exact le_of_not_gt fun a => no_clean y a c (r.mono w) (fun X x h => z X x (h.trans w))

lemma residual_above (d : Above V H) (c : Joined H) (r : AtMostHalf V H) :
    Above (leftOver V (H ∩ V.powerset)) H := by
  let W := leftOver V (H ∩ V.powerset)
  have b : #(H ∩ V.powerset)*2^#W ≤ 2^#V*#(H ∩ W.powerset) :=
    residual_density c r _ _ (by rw [mul_comm])
  have a := Nat.mul_lt_mul_of_pos_right d (show 0 < 2^#W by positivity)
  suffices t : 2^#V*2^#W < 2^#V*(4*#(H ∩ W.powerset)) from Nat.lt_of_mul_lt_mul_left t
  linarith only [a,b]

theorem strict_gap (d : 2^#V < 4*#(H ∩ V.powerset)) (u : 2*#(H ∩ V.powerset) < 2^#V)
    (c : Joined H) : ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  by_contra! b
  have r : AtMostHalf V H := b
  exact no_clean (le_trans (by decide : 2 ≤ 3) (intermediate c r d u))
    (residual_above d c r) c (r.mono sdiff_subset) (residual_clean V H)



theorem half_or_more (d : Above V H) (c : Joined H) (r : AtMostHalf V H) :
    2^#V ≤ 2*#(H ∩ V.powerset) := by
  by_contra! u
  obtain ⟨i,hi,w⟩ := strict_gap d u c
  exact w.not_ge (r i hi)

lemma promote (d : Above V H) (c : Joined H) (r : AtMostHalf V H) :
    TripleFC.Rich V H := by
  have := half_or_more d c r
  unfold TripleFC.Rich
  omega

theorem sizes (n : 2 ≤ #V) (d : 2^#V < 4*#(H ∩ V.powerset)) (c : Joined H)
    (r : AtMostHalf V H) :
    #(H ∩ V.powerset) = 2^#V ∨ 2*#(H ∩ V.powerset) = 2^#V :=
  TripleFC.sizes n (promote d c r) c r

theorem classification (n : 2 ≤ #V) (d : 2^#V < 4*#(H ∩ V.powerset))
    (c : Joined H) (r : AtMostHalf V H) :
    ∅ ∈ H ∧ (#(rest V H) ≤ 1 ∨ (#(rest V H) = 2 ∧ rest V H ∈ H)) ∧
    (∀ X ⊆ V, X ∈ H ↔ X ⊆ free V H ∨ (#(rest V H) = 2 ∧ rest V H ⊆ X)) ∧
    (∀ X ∈ H, ∀ Y ⊆ free V H, (X \ free V H) ∪ Y ∈ H) :=
  TripleFC.classification n (promote d c r) c r

/-- At the quarter endpoint, all but six marks are covered by singletons or pairs. -/
theorem uncovered (d : 2^#V ≤ 4*#(H ∩ V.powerset)) (c : Joined H)
    (r : AtMostHalf V H) :
    #(leftOver V (H ∩ V.powerset)) ≤ 6 := by
  by_contra! u
  have z := residual_density c r 1 4 (by simpa using d)
  simp only [one_mul] at z
  exact no_clean_large u z c (r.mono sdiff_subset) (residual_clean V H)


end Frankl.QuarterFC
