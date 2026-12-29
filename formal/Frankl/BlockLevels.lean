module

public import Frankl.ClassRefinement

/-!
# Generator levels in the complementary family
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {R : Finset α}

lemma opposite_iff (v : X ⊆ V) (w : Y ⊆ V) :
    V \ X ⊆ V \ Y ↔ Y ⊆ X := by
  constructor
  · intro h
    rw [← Finset.sdiff_sdiff_eq_self v,← Finset.sdiff_sdiff_eq_self w]
    exact sdiff_subset_sdiff Subset.rfl h
  exact fun h => sdiff_subset_sdiff Subset.rfl h

lemma same_rows (r : R ∈ C) (p : X ∈ gens C R) :
    Y ∈ gens C R ↔ ∀ Z ∈ C, X ⊆ Z ↔ Y ⊆ Z := by
  obtain ⟨s,g⟩ := mem_gens.mp p
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨e,v⟩ := mem_gens.mp h
    exact fun Z z => ⟨fun t => e.trans (g Z z t),fun t => s.trans (v Z z t)⟩
  exact mem_gens.mpr ⟨(h R r).mp s,fun Z z t => g Z z ((h Z z).mpr t)⟩

lemma complementary (a : A ⊆ V.powerset) (x : X ⊆ V)
    (r : R ∈ dual V A) (p : V \ X ∈ gens (dual V A) R) :
    dual V (block V A X) = gens (dual V A) R := by
  ext W
  constructor
  · intro w
    obtain ⟨Y,y,rfl⟩ := mem_image.mp w
    obtain ⟨s,g⟩ := mem_block.mp y
    apply (same_rows r p).mpr
    intro D d
    obtain ⟨Z,z,rfl⟩ := mem_image.mp d
    rw [opposite_iff x (mem_powerset.mp (a z)),opposite_iff s (mem_powerset.mp (a z))]
    exact g Z z
  intro w
  have s := (mem_gens.mp w).1.trans (mem_powerset.mp (dual_cube V A r))
  refine mem_image.mpr ⟨V \ W,mem_block.mpr ⟨sdiff_subset,?_⟩,
    Finset.sdiff_sdiff_eq_self s⟩
  intro Z z
  have t := (same_rows r p).mp w _ (mem_image_of_mem (fun D => V \ D) z)
  rw [opposite_iff x (mem_powerset.mp (a z))] at t
  rw [t,subset_sdiff,subset_sdiff]
  exact ⟨fun h => ⟨mem_powerset.mp (a z),h.2.symm⟩,fun h => ⟨s,h.2.symm⟩⟩

theorem weight (a : A ⊆ V.powerset) (c : Joined A) (x : X ∈ cone V A) :
    Classes.w (dual V A) (V \ X) = 1/(#(block V A X):ℝ) := by
  obtain ⟨v,Y,y,e⟩ := mem_cone.mp x
  obtain ⟨R,r,g⟩ := (dual_closed V c).gen_exists
    (y:=V \ X) ⟨V \ Y,mem_image_of_mem _ y,sdiff_subset_sdiff Subset.rfl e⟩
  rw [Classes.value r g,← complementary a v r g,dual_size (block_cube ..)]

lemma weight_positive (a : A ⊆ V.powerset) (x : X ⊆ V)
    (p : 0 < Classes.w (dual V A) (V \ X)) : X ∈ cone V A := by
  by_cases h : ∃ Y ∈ dual V A, V \ X ∈ gens (dual V A) Y
  · obtain ⟨Y,y,e⟩ := h
    obtain ⟨Z,z,rfl⟩ := mem_image.mp y
    exact mem_cone.mpr ⟨x,Z,z,(opposite_iff x (mem_powerset.mp (a z))).mp (mem_gens.mp e).1⟩
  exact False.elim ((Classes.absent h).not_gt p)

variable {k : ℕ}

theorem level_count (a : A ⊆ V.powerset) (c : Joined A) (p : 0 < k) :
    #(LevelGap.level V (dual V A) (1/k)) = #(small V A k) := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast p
  have eq : LevelGap.level V (dual V A) (1/k) = dual V (small V A k) := by
    ext Y
    constructor
    · intro y
      obtain ⟨d,t⟩ := mem_filter.mp y
      have v := mem_powerset.mp d
      have e := Finset.sdiff_sdiff_eq_self v
      rw [← e] at t
      have x := weight_positive a sdiff_subset (lt_of_lt_of_le (by positivity) t)
      refine mem_image.mpr ⟨V \ Y,mem_small.mpr ⟨x,?_⟩,e⟩
      have b : V \ Y ∈ block V A (V \ Y) := mem_block.mpr ⟨sdiff_subset,fun _ _ => Iff.rfl⟩
      have z : 0 < (#(block V A (V \ Y)):ℝ) := by exact_mod_cast card_pos.mpr ⟨_,b⟩
      rw [weight a c x,one_div_le_one_div pk z] at t
      exact_mod_cast t
    intro y
    obtain ⟨X,x,rfl⟩ := mem_image.mp y
    obtain ⟨d,u⟩ := mem_small.mp x
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
    rw [weight a c d]
    have b : X ∈ block V A X := mem_block.mpr ⟨(mem_cone.mp d).1,fun _ _ => Iff.rfl⟩
    have z : 0 < (#(block V A X):ℝ) := by exact_mod_cast card_pos.mpr ⟨_,b⟩
    exact one_div_le_one_div_of_le z (by exact_mod_cast u)
  rw [eq,dual_size (within ..)]

theorem first_eq (a : A ⊆ V.powerset) (c : Joined A) :
    small V A 1 = FullRows.inside V A := by
  have t := level_count a c (by decide : 0 < 1)
  norm_num only [Nat.cast_one,div_one] at t
  rw [one_level (dual_cube V A),number_singles a c] at t
  exact (eq_of_subset_of_card_le (first ..) t.symm.le).symm


end Frankl.SmallBlocks
