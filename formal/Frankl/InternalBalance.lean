module

public import Frankl.TightColumns

/-!
# Zero balance on the fibre with empty outside part
-/

@[expose] public section
namespace Frankl.EqualFaces
open Finset LocalWeights StopEvents Classes SingleFace DenseFC SharpFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def AtMostHalf (V : Finset α) (H : CubeFamily α) : Prop :=
  ∀ i ∈ V, 2*#(H.filter (i ∈ ·)) ≤ #H

lemma inside (H : CubeFamily α) (V : Finset α) : fibre H V ∅ = H ∩ V.powerset := by
  ext X
  rw [mem_fibre,mem_inter,mem_powerset]
  constructor
  · rintro ⟨Y,y,w,rfl⟩
    have a := sdiff_eq_empty_iff_subset.mp w
    rw [inter_eq_left.mpr a]
    exact ⟨y,a⟩
  rintro ⟨x,u⟩
  exact ⟨X,x,sdiff_eq_empty_iff_subset.mpr u,inter_eq_left.mpr u⟩

lemma AtMostHalf.score_le (r : AtMostHalf V H) {q : α → ℝ}
    (w : ∀ i ∈ V, 0 ≤ q i) : score V q H ≤ 0 := by
  refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (w _ hi) ?_
  rw [mark_eq]
  exact sub_nonpos.mpr (by exact_mod_cast r _ hi)

lemma no_surplus (p : P ⊆ V.powerset) (s : P ⊆ H) (c : Joined H)
    (e : ∅ ∈ H) (r : AtMostHalf V H) {q : α → ℝ} (w : ∀ i ∈ V, 0 ≤ q i)
    (f : FaceTest V P q) : score V q (H ∩ V.powerset) ≤ 0 := by
  have u : ∅ ∈ H.image (fun x => x \ V) := mem_image.mpr ⟨∅,e,empty_sdiff V⟩
  have g (Z) (_ : Z ∈ H.image (fun x => x \ V)) :
      0 ≤ score V q (fibre H V Z) :=
    SingleFace.sufficient w f _ fibre_internal (fibre_stable c s p)
  have t := single_le_sum g u
  rw [inside,← distribute] at t
  exact t.trans (r.score_le w)

theorem column_choice (p : P ⊆ V.powerset) (k : Hits V P) (n : 2 ≤ #V)
    (s : P ⊆ H) (c : Joined H) (e : ∅ ∈ H) (r : AtMostHalf V H) (hi : i ∈ V) :
    {i} ∈ H ∩ V.powerset ∨ ∃ j ∈ V.erase i, Partner (H ∩ V.powerset) i j := by
  have w (j) (hj : j ∈ V) : 0 ≤ prices V P j :=
    (show (0:ℝ) ≤ 67/3 by norm_num).trans (price_floor (k.floor hj))
  have a := no_surplus p s c e r w (faces p k n)
  have t : Stable P (H ∩ V.powerset) := by rw [← inside]; exact fibre_stable c s p
  exact alternatives p k n (subset_inter s p) inter_subset_right t
    (mem_inter.mpr ⟨e,mem_powerset.mpr (empty_subset _)⟩) a hi


lemma add_singleton (c : Joined H) (a : {i} ∈ H) (x : X ∈ H) :
    insert i X ∈ H := by simpa using c _ a _ x

theorem erase_singleton (c : Joined H) (a : {i} ∈ H) (x : X ∈ H)
    (r : 2*#(H.filter (i ∈ ·)) ≤ #H) : X.erase i ∈ H := by
  by_cases u : i ∈ X
  · let L := H.filter (i ∉ ·)
    let R := H.filter (i ∈ ·)
    have m : L.image (insert i) ⊆ R := by
      intro Y y
      obtain ⟨Z,z,rfl⟩ := mem_image.mp y
      exact mem_filter.mpr ⟨add_singleton c a (mem_filter.mp z).1,mem_insert_self ..⟩
    have w : #(L.image (insert i)) = #L := by
      refine card_image_of_injOn ?_
      intro Y y Z z eq
      simpa only [erase_insert (mem_filter.mp y).2,erase_insert (mem_filter.mp z).2]
        using congrArg (fun T => T.erase i) eq
    have z : #R + #L = #H := card_filter_add_card_filter_not (s:=H) (fun Y => i ∈ Y)
    change 2*#R ≤ #H at r
    have v : X ∈ R := mem_filter.mpr ⟨x,u⟩
    rw [← eq_of_subset_of_card_le m (by omega)] at v
    obtain ⟨Y,y,rfl⟩ := mem_image.mp v
    rw [erase_insert (mem_filter.mp y).2]
    exact (mem_filter.mp y).1
  rwa [erase_eq_of_notMem u]

end Frankl.EqualFaces
