module

public import Frankl.TripleDensity

/-!
# The internal density gap and classification at 39/148
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC AtomFC EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

lemma rich_empty (n : 2 ≤ #V) (d : Rich V H) (c : Joined H) (r : AtMostHalf V H) :
    ∅ ∈ H := by
  by_contra e
  obtain ⟨i,hi,w⟩ := density39 n d _ (FinerFC.empty_joined c) (subset_insert ..)
  rw [FinerFC.same_count,card_insert_of_notMem e] at w
  have := r _ hi
  omega

lemma no_clean (n : 2 ≤ #V) (d : Rich V H) (c : Joined H) (r : AtMostHalf V H)
    (z : NoSmall V H) : False := by
  obtain ⟨W,u,m,t|k⟩ := witness n d
  · exact DeepFC.no_clean m t c (r.mono u) (fun X x h => z X x (h.trans u))
  have a (X) (x : X ∈ H) (h : X ⊆ W) := z X x (h.trans u)
  have t := price_pos (P:=H ∩ W.powerset) inter_subset_right k
  have p (j) (hj : j ∈ W) := (t _ hj).le
  have f (X) (x : X ∈ atoms (H ∩ W.powerset)) : 3 ≤ #X := by
    obtain ⟨y,h,_⟩ := mem_atoms.mp x
    exact a X (mem_inter.mp y).1 (mem_powerset.mp (mem_inter.mp y).2) h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #W by omega)
  have q := minimum_margin inter_subset_right inter_subset_left c (rich_empty n d c r)
    p (faces39 inter_subset_right k m) hi le_rfl f
  norm_num at q
  linarith only [q,t i hi,(r.mono u).score_le p]

theorem strict_gap (d : Rich V H) (u : 2*#(H ∩ V.powerset) < 2^#V) (c : Joined H) :
    ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  by_contra! b
  have r : AtMostHalf V H := b
  have t : 2^#V < 4*#(H ∩ V.powerset) := by unfold Rich at d;omega
  exact no_clean (le_trans (by decide : 2 ≤ 3) (intermediate c r t u))
    (residual_density c r 39 148 d) c (r.mono sdiff_subset) (residual_clean V H)

theorem half_or_more (d : Rich V H) (c : Joined H) (r : AtMostHalf V H) :
    2^#V ≤ 2*#(H ∩ V.powerset) := by
  by_contra! v
  obtain ⟨i,hi,w⟩ := strict_gap d v c
  exact w.not_ge (r i hi)

lemma promote (d : Rich V H) (c : Joined H) (r : AtMostHalf V H) : Dense V H := by
  have t := half_or_more d c r
  unfold EqualFaces.Dense
  omega

theorem sizes (n : 2 ≤ #V) (d : Rich V H) (c : Joined H) (r : AtMostHalf V H) :
    #(H ∩ V.powerset) = 2^#V ∨ 2*#(H ∩ V.powerset) = 2^#V :=
  EqualFaces.sizes n (promote d c r) c r

theorem classification (n : 2 ≤ #V) (d : Rich V H) (c : Joined H) (r : AtMostHalf V H) :
    ∅ ∈ H ∧ (#(rest V H) ≤ 1 ∨ (#(rest V H) = 2 ∧ rest V H ∈ H)) ∧
    (∀ X ⊆ V, X ∈ H ↔ X ⊆ free V H ∨ (#(rest V H) = 2 ∧ rest V H ⊆ X)) ∧
    (∀ X ∈ H, ∀ Y ⊆ free V H, (X \ free V H) ∪ Y ∈ H) :=
  ⟨rich_empty n d c r,restricted_size n (promote d c r) c r,
    fun _ s => internal_iff n (promote d c r) c r s, fun _ x _ y => free_product c r x y⟩

end Frankl.TripleFC
