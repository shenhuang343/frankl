module

public import Frankl.PieceRigidity

/-!
# At equality the middle consists of a single full layer
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def NoInnerSplit (K : CubeFamily α) (i j : α) :=
  ∀ X ∈ K, X ⊆ ({i,j} : Finset α) → intact X {i,j}

lemma NoInnerSplit.out (h : NoInnerSplit K i j) (x : X ∈ middle K B i j) :
    ¬ X ⊆ ({i,j} : Finset α) := by
  intro u
  obtain ⟨v,w⟩ := mem_sdiff.mp x
  apply w
  rcases h _ (mem_sdiff.mp v).1 u with e|e
  · have a : X = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun _ y => disjoint_left.mp e y (u y))
    exact mem_insert.mpr (.inl a)
  exact mem_insert.mpr (.inr (mem_singleton.mpr (Subset.antisymm u e)))

lemma Pieces.mid_toggle (p : Pieces K A B i j) (h : NoInnerSplit K i j) :
    SwapBlock (middle K B i j) {i,j} := by
  intro X x
  have n := h.out x
  obtain ⟨a,b⟩ := p.rest _ (mem_sdiff.mp x).1
  have r (Y : Finset α) (g : Y ∈ ({∅,{i,j}} : CubeFamily α)) : Y ⊆ ({i,j} : Finset α) := by
    rcases mem_insert.mp g with y|y
    · rw [y];exact empty_subset _
    rw [mem_singleton.mp y]
  refine ⟨mem_sdiff.mpr ⟨a,fun g => n (subset_union_left.trans (r _ g))⟩,
    mem_sdiff.mpr ⟨b,fun g => n ?_⟩⟩
  intro l u
  exact by_contra fun v => v (r _ g (mem_sdiff.mpr ⟨u,v⟩))

lemma only_layer (s : SwapBlock H {i,j}) (v : #H = 4) (e : i ≠ j)
    (t : ¬ intact X {i,j})
    (a : insert (X \ {i,j}) ({X,X ∪ {i,j}} : CubeFamily α) ⊆ H) :
    H = layerAt {i,j} (X \ {i,j}) := by
  let U := ({i,j} : Finset α)
  have u : U.Nonempty := ⟨i,mem_insert_self ..⟩
  have d : Disjoint (X \ U) U := disjoint_sdiff.symm
  have x : X ≠ X ∪ U := fun w => t (Or.inr (w.symm ▸ subset_union_right))
  refine eq_of_subset_of_card_le ?_ (by rw [layer_count d,card_pair e,v];exact le_rfl)
  intro Y y
  by_contra n
  have w := (s.sdiff d).at_least u ⟨Y,mem_sdiff.mpr ⟨y,n⟩⟩
  have b : insert (X \ U) ({X,X ∪ U} : CubeFamily α) ⊆ layerAt U (X \ U) := by
    simp only [insert_subset_iff,singleton_subset_iff,layer_at d,sdiff_sdiff_left,
      union_self,union_sdiff_distrib,sdiff_self,sup_bot_eq,and_self]
  have z := card_le_card (subset_inter a b)
  rw [card_insert_of_notMem (missing_two t),card_pair x] at z
  have c := card_sdiff_add_card_inter H (layerAt U (X \ U))
  dsimp only [U] at *
  omega



lemma binary_form (s : SwapBlock H U) (u : U.Nonempty) (h : #H = 2) :
    ∃ Y, Disjoint Y U ∧ H = {Y,Y ∪ U} := by
  obtain ⟨X,x⟩ := card_pos.mp (show 0 < #H by omega)
  obtain ⟨a,b⟩ := block_chunk u s x
  refine ⟨X \ U,disjoint_sdiff.symm,?_⟩
  rw [sdiff_union_self_eq_union]
  exact (eq_of_subset_of_card_le a (by omega)).symm

lemma left_only (s : ¬ intact X {i,j}) (z : bias {X,X ∪ {i,j}} j = 0) :
    X = insert i (X \ {i,j}) := by
  have e : X ≠ X ∪ {i,j} := fun w => s (Or.inr (w.symm ▸ subset_union_right))
  have t : j ∉ X := by
    intro u
    have g : ({X,X ∪ {i,j}} : CubeFamily α).filter (j ∈ ·) = {X,X ∪ {i,j}} := by
      ext
      simp only [mem_filter,mem_insert,mem_singleton]
      have : j ∈ X ∪ {i,j} := mem_union_left _ u
      grind
    rw [bias,g,card_pair e] at z
    norm_num at z
  have a : i ∈ X := by
    by_contra n
    exact s (Or.inl (by simp [n,t]))
  ext l
  simp only [mem_insert,mem_sdiff,mem_singleton]
  grind


end Frankl.SharpRay
