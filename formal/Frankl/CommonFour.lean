module

public import Frankl.TopFour

/-!
# A common set of four rows in both split projections
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma Pieces.addA (p : Pieces K A B i j) : canAdd A {i,j} :=
  fun _ x => p.stable.2 _ x _ p.pair

lemma mixed_pick (u : (Mixed K i j).Nonempty) :
    ∃ X ∈ K, X ∩ {i,j} = {i} := by
  obtain ⟨X,x⟩ := u
  obtain ⟨f,g,h⟩ := mixed_member.mp x
  exact ⟨_,f,by ext l;simp only [mem_inter,mem_insert,mem_singleton];grind⟩

lemma Pieces.all_top (p : Pieces K A B i j) : UpperCube {i,j} K := by
  have x := holds_support p.closed p.empty (A:=K) Subset.rfl
  have y : outside K {i,j} ∈ K := (p.coreSwap _ x).2
  intro X z
  refine join_top p.closed y (fun l u => ?_) z
  have w : ∃ Y ∈ K, Y ∩ {i,j} = {l} := by
    rcases mem_insert.mp u with t|t
    · subst l
      exact mixed_pick p.left
    rw [mem_singleton.mp t,pair_comm i j]
    exact mixed_pick p.right
  obtain ⟨Y,t,e⟩ := w
  have h := p.closed _ y _ t
  rw [← sdiff_union_inter Y {i,j},← union_assoc,union_eq_left.mpr (outside_max t _),e] at h
  exact h

lemma Pieces.to_top (p : Pieces K A B i j) (f : Stable K H) (s : H ⊆ K)
    (u : X ∈ H) (d : Disjoint X {i,j}) :
    layerAt {i,j} (outside K {i,j}) ⊆ H := by
  have w := outside_max (s u) {i,j}
  rw [sdiff_eq_self_of_disjoint d] at w
  intro Y y
  obtain ⟨U,v,T,t,rfl⟩ := box_elim y
  rw [mem_singleton.mp v]
  have k := f.2 _ u _ (p.all_top _ (mem_powerset.mp t))
  rwa [union_eq_right.mpr (w.trans subset_union_left)] at k

lemma Pieces.A_pos (p : Pieces K A B i j) : A.Nonempty := by
  by_contra n
  have t := p.gap
  simp [not_nonempty_iff_eq_empty.mp n,bias] at t

lemma Pieces.fourB (p : Pieces K A B i j) :
    layerAt {i,j} (outside K {i,j}) ⊆ B := by
  have e := p.equal
  obtain ⟨_,x⟩ := (show B.Nonempty by rw [← card_pos,← e];exact card_pos.mpr p.A_pos)
  exact p.to_top p.other p.large (p.secondSwap _ x).2 disjoint_sdiff.symm

lemma layer_pair_size (e : i ≠ j) (K : CubeFamily α) :
    #(layerAt {i,j} (outside K {i,j})) = 4 := by
  rw [layer_count (outside_disjoint ..),card_pair e]
  rfl

lemma Pieces.fourA (p : Pieces K A B i j) :
    layerAt {i,j} (outside K {i,j}) ⊆ A := by
  by_cases w : (absent A {i,j}).Nonempty
  · obtain ⟨X,x⟩ := w
    obtain ⟨u,d⟩ := mem_filter.mp x
    exact p.to_top p.stable p.small u d
  have t := p.gap
  rw [cut_slack p.addA,not_nonempty_iff_eq_empty.mp w,card_empty] at t
  have v : #(UniversalFC.drop A {i,j}) = 1 := by omega
  obtain ⟨Z,z⟩ := card_eq_one.mp v
  have b (Y) (y : Y ∈ A) : Y \ {i,j} = Z := mem_singleton.mp (z ▸ mem_image_of_mem _ y)
  have g : A ⊆ layerAt {i,j} Z := by
    obtain ⟨X,x⟩ := p.A_pos
    have d : Disjoint Z {i,j} := by rw [← b X x];exact disjoint_sdiff.symm
    exact fun _ k => (layer_at d).mpr (b _ k)
  obtain ⟨X,x⟩ := p.A_pos
  have d : Disjoint Z {i,j} := by rw [← b X x];exact disjoint_sdiff.symm
  have n : Z ∈ layerAt {i,j} Z := (layer_at d).mpr (sdiff_eq_self_of_disjoint d)
  have l := card_le_card p.fourB
  rw [layer_pair_size p.ne] at l
  have k := eq_of_subset_of_card_le g (by rw [layer_count d,card_pair p.ne,p.equal];omega)
  exact (w ⟨Z,mem_filter.mpr ⟨k.symm ▸ n,d⟩⟩).elim


end Frankl.SharpRay
