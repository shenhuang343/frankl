module

public import Frankl.ElevenFortieths
public import Frankl.ResidualDensity

/-!
# The internal density gap extends to eleven fortieths
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC AtomFC EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


abbrev Rich (V : Finset α) (H : CubeFamily α) :=
  11*2^#V ≤ 40*#(H ∩ V.powerset)

lemma rich_empty (n : 2 ≤ #V) (d : Rich V H) (c : Joined H) (r : AtMostHalf V H) :
    ∅ ∈ H := by
  by_contra e
  obtain ⟨i,hi,w⟩ := DeepFC.density n d _ (FinerFC.empty_joined c) (subset_insert ..)
  rw [FinerFC.same_count,card_insert_of_notMem e] at w
  have := r _ hi
  omega

lemma no_clean (n : 2 ≤ #V) (d : Rich V H) (c : Joined H) (r : AtMostHalf V H)
    (z : NoSmall V H) : False := by
  let D := V.powerset.filter fun W => 2 ≤ #W ∧ Rich W H
  have v : V ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n,d⟩
  obtain ⟨W,w,e⟩ := exists_min_image D card ⟨V,v⟩
  obtain ⟨s,m,g⟩ := mem_filter.mp w
  have u := mem_powerset.mp s
  have a (X) (x : X ∈ H) (h : X ⊆ W) := z X x (h.trans u)
  by_cases b : #W ≤ 3
  · have p : Dense W H := by
      unfold Rich at g
      unfold EqualFaces.Dense
      rcases (show #W = 2 ∨ #W = 3 by omega) with j|j <;> rw [j] at g ⊢ <;> omega
    have t : NoSingle W H := by
      intro i hi y
      have q := a _ y (singleton_subset_iff.mpr hi) (singleton_nonempty i)
      simp at q
    obtain ⟨i,hi,j,hj,y⟩ := tiny_pair t m b p
    have q := a _ y (insert_subset_iff.mpr
      ⟨hi,singleton_subset_iff.mpr (mem_of_mem_erase hj)⟩) (insert_nonempty ..)
    exact (show ¬3 ≤ 2 by decide) (q.trans (two_le i j))
  have l (X) (x : X ⊆ W) (p : 2 ≤ #X) (y : #X < #W) :
      40*#(H ∩ W.powerset ∩ X.powerset) ≤ 11*2^#X := by
    rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr x)]
    by_contra! k
    exact y.not_ge (e X (mem_filter.mpr ⟨mem_powerset.mpr (x.trans u),p,k.le⟩))
  have k : DeepFC.Hits W (H ∩ W.powerset) := by
    refine DeepFC.min_hits inter_subset_right g ?_ ?_
    · intro i hi
      have := card_erase_add_one hi
      exact l _ (erase_subset ..) (by omega) (by omega)
    intro i hi j hj
    have := card_erase_add_one hi
    have := card_erase_add_one hj
    exact l _ ((erase_subset ..).trans (erase_subset ..)) (by omega) (by omega)
  have t (j) (hj : j ∈ W) : 268 ≤ fees W (H ∩ W.powerset) j :=
    weight_floor (k.floor hj)
  have p (j) (hj : j ∈ W) := (show (0:ℝ) ≤ 268 by norm_num).trans (t _ hj)
  have f (X) (x : X ∈ atoms (H ∩ W.powerset)) : 3 ≤ #X := by
    obtain ⟨y,h,_⟩ := mem_atoms.mp x
    exact a X (mem_inter.mp y).1 (mem_powerset.mp (mem_inter.mp y).2) h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #W by omega)
  have q := minimum_margin inter_subset_right inter_subset_left c (rich_empty n d c r)
    p (DeepFC.faces inter_subset_right k m) hi le_rfl f
  norm_num at q
  linarith only [q,t i hi,(r.mono u).score_le p]

theorem strict_gap (d : Rich V H) (u : 2*#(H ∩ V.powerset) < 2^#V) (c : Joined H) :
    ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  by_contra! b
  have r : AtMostHalf V H := b
  have t : 2^#V < 4*#(H ∩ V.powerset) := by unfold Rich at d;omega
  exact no_clean (le_trans (by decide : 2 ≤ 3) (intermediate c r t u))
    (residual_density c r 11 40 d) c (r.mono sdiff_subset) (residual_clean V H)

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

end Frankl.DeepFC
