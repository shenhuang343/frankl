module

public import Frankl.ElevenSixths
public import Frankl.DensePower

/-!
# Upper faces refine generator classes at every size
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Points containing exactly the same rows. -/
def block (V : Finset α) (P : CubeFamily α) (X : Finset α) :=
  V.powerset.filter fun W => ∀ R ∈ P, R ⊆ X ↔ R ⊆ W

lemma mem_block : W ∈ block V P X ↔ W ⊆ V ∧ ∀ R ∈ P, R ⊆ X ↔ R ⊆ W := by
  simp only [block,mem_filter,mem_powerset]

lemma block_cube (V : Finset α) (P : CubeFamily α) (X : Finset α) :
    block V P X ⊆ V.powerset := filter_subset ..

/-- Generator classes of size at most k, counted by their total volume. -/
def small (V : Finset α) (P : CubeFamily α) (k : ℕ) :=
  (cone V P).filter fun X => #(block V P X) ≤ k

variable {k l : ℕ}

lemma mem_small : X ∈ small V P k ↔ X ∈ cone V P ∧ #(block V P X) ≤ k :=
  mem_filter

lemma within (V : Finset α) (P : CubeFamily α) (k : ℕ) :
    small V P k ⊆ V.powerset := fun _ x =>
  mem_powerset.mpr (mem_cone.mp (mem_small.mp x).1).1

lemma contained (s : Stable A B) (v : X ∈ cone V B) :
    block V B X ⊆ block V A X := by
  obtain ⟨_,Y,y,d⟩ := mem_cone.mp v
  intro W w
  obtain ⟨m,u⟩ := mem_block.mp w
  have e := (u Y y).mp d
  refine mem_block.mpr ⟨m,fun R r => ?_⟩
  exact ⟨fun f => subset_union_right.trans ((u _ (s.2 _ y _ r)).mp (union_subset d f)),
    fun f => subset_union_right.trans ((u _ (s.2 _ y _ r)).mpr (union_subset e f))⟩

theorem refine_block (s : Stable A B) (y : Y ∈ B) (X V : Finset α) :
    #(block V B (X ∪ Y)) ≤ #(block V A X) := by
  have h (W) (w : W ∈ block V B (X ∪ Y)) : Y ⊆ W :=
    ((mem_block.mp w).2 _ y).mp subset_union_right
  apply card_le_card_of_injOn (fun W => W \ (Y \ X))
  · intro W w
    obtain ⟨m,u⟩ := mem_block.mp w
    refine mem_block.mpr ⟨sdiff_subset.trans m,fun R r => ?_⟩
    constructor
    · intro f j t
      have v := (u _ (s.2 _ y _ r)).mp (union_subset subset_union_right
        (f.trans subset_union_left))
      exact mem_sdiff.mpr ⟨v (mem_union_right _ t),fun g => (mem_sdiff.mp g).2 (f t)⟩
    intro f j t
    have v := (u _ (s.2 _ y _ r)).mpr (union_subset (h W w) (f.trans sdiff_subset))
    rcases mem_union.mp (v (mem_union_right _ t)) with a|a
    · exact a
    exact by_contra fun b => (mem_sdiff.mp (f t)).2 (mem_sdiff.mpr ⟨a,b⟩)
  intro W w Z z e
  change W \ (Y \ X) = Z \ (Y \ X) at e
  have g := congrArg (fun D => D ∪ (Y \ X)) e
  simpa only [sdiff_union_of_subset (sdiff_subset.trans (h W w) : Y \ X ⊆ W),
    sdiff_union_of_subset (sdiff_subset.trans (h Z z) : Y \ X ⊆ Z)] using g

theorem transfer (s : Stable A B) (b : B ⊆ V.powerset) (k : ℕ) :
    #(small V A k) * #(cone V B) ≤ #(small V B k) * 2^#V := by
  apply UnionImage.product (within ..) (within ..)
  intro X x Y y
  obtain ⟨v,t⟩ := mem_small.mp x
  exact mem_small.mpr ⟨mem_cone.mpr ⟨union_subset (mem_cone.mp v).1
    (mem_powerset.mp (b y)),Y,y,subset_union_right⟩,(refine_block s y X V).trans t⟩



theorem first (V : Finset α) (P : CubeFamily α) :
    FullRows.inside V P ⊆ small V P 1 := by
  intro X x
  obtain ⟨v,g⟩ := FullRows.mem_inside.mp x
  refine mem_small.mpr ⟨mem_cone.mpr ⟨v,X,FullRows.sub x,Subset.rfl⟩,?_⟩
  have b : block V P X ⊆ {X} := by
    intro W u
    obtain ⟨t,e⟩ := mem_block.mp u
    have h := (e _ (FullRows.sub x)).mp Subset.rfl
    exact mem_singleton.mpr (Subset.antisymm ((e _ (g W t h)).mpr Subset.rfl) h)
  simpa using card_le_card b

theorem comparison (f : k ≤ l) (V : Finset α) (P : CubeFamily α) :
    small V P k ⊆ small V P l :=
  fun _ x => mem_small.mpr ⟨(mem_small.mp x).1,(mem_small.mp x).2.trans f⟩

lemma erase_ground (s : W ⊆ insert i V) : W.erase i ⊆ V := by
  intro j t
  exact (mem_insert.mp (s (mem_of_mem_erase t))).resolve_left (ne_of_mem_erase t)

lemma base_rows (hi : i ∉ V) (a : A ⊆ V.powerset) (x : X ∈ cone V A)
    (B : CubeFamily α) :
    X ∈ cone (insert i V) (stack i A B) ∧
    #(block (insert i V) (stack i A B) X) ≤ #(block V A X)*2 := by
  obtain ⟨v,R,r,d⟩ := mem_cone.mp x
  refine ⟨mem_cone.mpr ⟨v.trans (subset_insert ..), R,mem_union_left _ r,d⟩,?_⟩
  have t : block (insert i V) (stack i A B) X ⊆ stack i (block V A X) (block V A X) := by
    intro W w
    obtain ⟨u,g⟩ := mem_block.mp w
    have e : W.erase i ∈ block V A X := by
      refine mem_block.mpr ⟨erase_ground u,fun T q => ?_⟩
      rw [g _ (mem_union_left _ q)]
      exact ⟨fun s _ r => mem_erase.mpr ⟨fun f => off hi a q (f ▸ r),s r⟩,
        fun s => s.trans (erase_subset ..)⟩
    by_cases z : i ∈ W
    · exact mem_union_right _ (mem_image.mpr ⟨_,e,insert_erase z⟩)
    rw [erase_eq_of_notMem z] at e
    exact mem_union_left _ e
  simpa only [stack_size hi (block_cube ..) (block_cube ..),mul_two] using card_le_card t

lemma upper_rows (hi : i ∉ V) (b : B ⊆ V.powerset) (x : X ∈ cone V B)
    (A : CubeFamily α) :
    insert i X ∈ cone (insert i V) (stack i A B) ∧
    #(block (insert i V) (stack i A B) (insert i X)) ≤ #(block V B X) := by
  obtain ⟨v,R,r,d⟩ := mem_cone.mp x
  refine ⟨mem_cone.mpr ⟨insert_subset_insert i v,insert i R,
    mem_union_right _ (mem_image_of_mem _ r),insert_subset_insert i d⟩,?_⟩
  have t : block (insert i V) (stack i A B) (insert i X) ⊆
      (block V B X).image (insert i) := by
    intro W w
    obtain ⟨u,g⟩ := mem_block.mp w
    have bld (T : Finset α) (q : T ∈ B) :=
      g (insert i T) (mem_union_right _ (mem_image_of_mem _ q))
    have z := (bld R r).mp (insert_subset_insert i d) (mem_insert_self ..)
    refine mem_image.mpr ⟨W.erase i,mem_block.mpr ⟨erase_ground u,fun T q => ?_⟩,insert_erase z⟩
    constructor
    · exact fun s _ e => mem_erase.mpr ⟨fun f => off hi b q (f ▸ e),
        (bld T q).mp (insert_subset_insert i s) (mem_insert_of_mem e)⟩
    intro s j e
    have h := (bld T q).mpr (insert_subset z (s.trans (erase_subset ..))) (mem_insert_of_mem e)
    exact (mem_insert.mp h).resolve_left (fun f => off hi b q (f ▸ e))
  exact (card_le_card t).trans card_image_le

theorem two_faces (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (k : ℕ) :
    #(small V A k)+#(small V B (2*k)) ≤ #(small (insert i V) (stack i A B) (2*k)) := by
  rw [← stack_size hi (within ..) (within ..)]
  apply card_le_card
  intro X x
  rcases mem_union.mp x with z|z
  · obtain ⟨d,f⟩ := mem_small.mp z
    obtain ⟨q,r⟩ := base_rows hi a d B
    exact mem_small.mpr ⟨q,r.trans (by omega)⟩
  obtain ⟨Y,w,rfl⟩ := mem_image.mp z
  obtain ⟨d,f⟩ := mem_small.mp w
  obtain ⟨q,r⟩ := upper_rows hi b d A
  exact mem_small.mpr ⟨q,r.trans f⟩

theorem second (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    #(FullRows.inside V A) + #(FullRows.inside V B) ≤
      #(small (insert i V) (stack i A B) 2) := by
  exact le_trans (Nat.add_le_add (card_le_card (first ..))
    (card_le_card ((first ..).trans (comparison (by decide : 1 ≤ 2) ..)))) (two_faces hi a b 1)


end Frankl.SmallBlocks
