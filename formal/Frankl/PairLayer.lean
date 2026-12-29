module

public import Frankl.ShortBlocks
public import Frankl.CodedWitness

/-!
# A test correcting the bias of one pair
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {l : α}

def layer (V U : Finset α) (i j : α) :=
  V.powerset.filter (fun X => X ⊆ U → i ∈ X → j ∈ X)

def scale (U : Finset α) := 2^(#U-2)

lemma layer_fit : layer V U i j ⊆ V.powerset := filter_subset ..

lemma layer_closed (V U : Finset α) (i j : α) : Joined (layer V U i j) := by
  intro X x Y y
  obtain ⟨a,b⟩ := mem_filter.mp x
  obtain ⟨m,n⟩ := mem_filter.mp y
  refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp a) (mem_powerset.mp m)),?_⟩
  intro s h
  rcases mem_union.mp h with w|w
  · exact mem_union_left _ (b (subset_union_left.trans s) w)
  exact mem_union_right _ (n (subset_union_right.trans s) w)

lemma Mate.layer_in (m : Mate P i j) (p : P ⊆ V.powerset) (d : Deletable P) :
    P ⊆ layer V (covered P) i j :=
  fun _ x => mem_filter.mpr ⟨p x, m.implication d x⟩

lemma missing_layer (u : U ⊆ V) (hi : i ∈ U) (ne : i ≠ j) :
    V.powerset \ layer V U i j =
      box ({({i} : Finset α)} : CubeFamily α) (U \ {i,j}).powerset := by
  ext X
  constructor
  · intro x
    obtain ⟨m,f⟩ := mem_sdiff.mp x
    have g : ¬(X ⊆ U → i ∈ X → j ∈ X) := fun r => f (mem_filter.mpr ⟨m,r⟩)
    push Not at g
    obtain ⟨a,b,c⟩ := g
    have s : X.erase i ⊆ U \ {i,j} := by
      intro l t
      obtain ⟨r,w⟩ := mem_erase.mp t
      exact mem_sdiff.mpr ⟨a w,fun e => c (mem_singleton.mp ((mem_insert.mp e).resolve_left r) ▸ w)⟩
    have z := box_intro (mem_singleton_self ({i} : Finset α)) (mem_powerset.mpr s)
    rwa [singleton_union,insert_erase b] at z
  intro x
  obtain ⟨A,a,B,b,rfl⟩ := box_elim x
  rw [mem_singleton.mp a]
  have m := mem_powerset.mp b
  have r : {i} ∪ B ⊆ U :=
    union_subset (singleton_subset_iff.mpr hi) (m.trans sdiff_subset)
  refine mem_sdiff.mpr ⟨mem_powerset.mpr (r.trans u),fun e => ?_⟩
  have t := (mem_filter.mp e).2 r (mem_union_left _ (mem_singleton_self i))
  have v := (mem_union.mp t).resolve_left (fun s => ne (mem_singleton.mp s).symm)
  exact (mem_sdiff.mp (m v)).2 (mem_insert_of_mem (mem_singleton_self j))

lemma layer_pair (u : U ⊆ V) (hi : i ∈ U) (hj : j ∈ U) (hl : l ∈ U) :
    mark l (layer V U i j) =
    (if l = j then (scale U:ℝ) else 0) - (if l = i then (scale U:ℝ) else 0) := by
  by_cases ne : i = j
  · subst j
    have a : layer V U i i = V.powerset := by ext; simp [layer]
    rw [a,cube_mark (u hl),sub_self]
  let W : Finset α := {i,j}
  let A : CubeFamily α := {{i}}
  have w : W ⊆ U := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have a : A ⊆ W.powerset :=
    singleton_subset_iff.mpr (mem_powerset.mpr (singleton_subset_iff.mpr (mem_insert_self ..)))
  have b := sum_sdiff (show layer V U i j ⊆ V.powerset from layer_fit)
    (f:=fun X => if l ∈ X then (1:ℝ) else -1)
  change mark l (V.powerset \ layer V U i j) + mark l (layer V U i j) = mark l V.powerset at b
  rw [missing_layer u hi ne,cube_mark (u hl)] at b
  have r : #(U \ W).powerset = scale U := by
    rw [card_powerset,card_sdiff_of_subset w,show #W = 2 from card_pair ne]
    rfl
  by_cases z : l ∈ W
  · rw [box_mark disjoint_sdiff a Subset.rfl z,r] at b
    rcases mem_insert.mp z with h|h
    · subst l
      simp [A,mark,ne] at b ⊢
      linarith only [b]
    rw [mem_singleton.mp h] at b ⊢
    simp [A,mark,Ne.symm ne] at b ⊢
    linarith only [b]
  have f : l ∈ U \ W := mem_sdiff.mpr ⟨hl,z⟩
  rw [box_symm,box_mark disjoint_sdiff.symm Subset.rfl a f,cube_mark f,mul_zero,zero_add] at b
  rw [b]
  simp only [W,mem_insert,mem_singleton,not_or] at z
  simp [z.1,z.2]


lemma layer_upper (u : U ⊆ V) (hi : i ∈ U) (hl : l ∈ V) :
    mark l (layer V U i j) ≤ (2:ℝ)^#U := by
  have w := sum_sdiff (show layer V U i j ⊆ V.powerset from layer_fit)
    (f:=fun X => if l ∈ X then (1:ℝ) else -1)
  change mark l (V.powerset \ layer V U i j) + mark l (layer V U i j) = mark l V.powerset at w
  rw [cube_mark hl] at w
  by_cases ne : i = j
  · subst j
    rw [show layer V U i i = V.powerset by ext; simp [layer],cube_mark hl]
    positivity
  rw [missing_layer u hi ne] at w
  have m : box ({({i} : Finset α)} : CubeFamily α) (U \ {i,j}).powerset ⊆ U.powerset := by
    intro X x
    obtain ⟨A,a,B,b,rfl⟩ := box_elim x
    rw [mem_singleton.mp a]
    exact mem_powerset.mpr (union_subset (singleton_subset_iff.mpr hi)
      ((mem_powerset.mp b).trans sdiff_subset))
  linarith only [w,mark_min m l]

end Frankl.AtomFC
