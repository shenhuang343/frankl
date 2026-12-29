module

public import Frankl.TripleSlack

/-!
# The very top level of the generator weights
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def singles (C : CubeFamily α) := C.filter fun X => #(gens C X) = 1

lemma own_generator (C : CubeFamily α) (X : Finset α) : X ∈ gens C X :=
  mem_gens.mpr ⟨Subset.rfl,fun _ _ s => s⟩

lemma alone (p : B ⊆ V.powerset) (c : Joined B) (x : X ∈ B) :
    #(gens (dual V B) (V \ X)) = 1 ↔ X ∈ FullRows.inside V B := by
  have z := mem_powerset.mp (p x)
  constructor
  · intro e
    by_contra a
    obtain ⟨i,v,d⟩ := FullRows.missing p c x a
    have g : V \ insert i X ∈ gens (dual V B) (V \ X) := by
      refine mem_gens.mpr ⟨sdiff_subset_sdiff Subset.rfl (subset_insert ..),?_⟩
      intro Z w u
      obtain ⟨Y,y,rfl⟩ := mem_image.mp w
      have s : Y ⊆ insert i X := by
        rw [← Finset.sdiff_sdiff_eq_self (mem_powerset.mp (p y)),
          ← Finset.sdiff_sdiff_eq_self (insert_subset v z)]
        exact sdiff_subset_sdiff Subset.rfl u
      have r : Y ⊆ X := by
        rw [← recover c x d]
        exact fun j jh => mem_biUnion.mpr ⟨Y,mem_filter.mpr ⟨y,s⟩,jh⟩
      exact sdiff_subset_sdiff Subset.rfl r
    have eq := card_le_one.mp (le_of_eq e) (V \ X) (own_generator ..) _ g
    have m : i ∉ X := fun f => d ((insert_eq_of_mem f).symm ▸ x)
    have h : i ∈ V \ insert i X := eq ▸ mem_sdiff.mpr ⟨v,m⟩
    exact (mem_sdiff.mp h).2 (mem_insert_self ..)
  intro e
  have t : gens (dual V B) (V \ X) = {V \ X} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨own_generator ..,fun Y y => ?_⟩
    obtain ⟨s,h⟩ := mem_gens.mp y
    have d : Y ⊆ V := s.trans sdiff_subset
    have f : V \ Y ∈ B :=
      (mem_inside.mp e).2 _ sdiff_subset
        (subset_sdiff.mpr ⟨z,(subset_sdiff.mp s).2.symm⟩)
    have b : Y ∈ dual V B :=
      mem_image.mpr ⟨_,f,Finset.sdiff_sdiff_eq_self d⟩
    exact Subset.antisymm s (h Y b Subset.rfl)
  rw [t,card_singleton]

lemma number_singles (p : B ⊆ V.powerset) (c : Joined B) :
    #(singles (dual V B)) = #(FullRows.inside V B) := by
  have eq : singles (dual V B) = dual V (FullRows.inside V B) := by
    ext X
    constructor
    · intro x
      obtain ⟨m,e⟩ := mem_filter.mp x
      obtain ⟨Y,y,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨Y,(alone p c y).mp e,rfl⟩
    intro x
    obtain ⟨Y,y,rfl⟩ := mem_image.mp x
    have z := FullRows.sub y
    exact mem_filter.mpr ⟨mem_image_of_mem _ z,(alone p c z).mpr y⟩
  rw [eq,dual_size (FullRows.high V B).1]


lemma one_level (p : C ⊆ V.powerset) : LevelGap.level V C 1 = singles C := by
  ext X
  refine ⟨fun x => ?_,fun x => ?_⟩
  · have h := (mem_filter.mp x).2
    by_cases t : ∃ Y ∈ C, X ∈ gens C Y
    · obtain ⟨Y,y,g⟩ := t
      rw [value y g] at h
      have pos := gen_pos C Y
      have v : (0:ℝ) < #(gens C Y) := by exact_mod_cast pos
      have o := (le_div_iff₀ v).mp h
      rw [one_mul] at o
      have k : #(gens C Y) ≤ 1 := by exact_mod_cast o
      have eq := card_le_one.mp k X g Y (own_generator ..)
      subst X
      exact mem_filter.mpr ⟨y,by omega⟩
    rw [absent t] at h
    exact False.elim (one_pos.not_ge h)
  obtain ⟨u,v⟩ := mem_filter.mp x
  refine mem_filter.mpr ⟨p u,?_⟩
  rw [value u (own_generator ..),v,Nat.cast_one,div_one]

lemma top_height (C : CubeFamily α) :
    height C 1 = #C ∧ height C (1/2) = (#C:ℝ) - #(singles C)/2 := by
  have f : ∀ X, (1:ℝ) ≤ #(gens C X) :=
    fun X => by exact_mod_cast gen_pos C X
  constructor
  · unfold height
    simp only [one_mul,min_eq_left (f _),sum_const,nsmul_eq_mul,mul_one]
  have e (X : Finset α) : min (1:ℝ) (1/2*#(gens C X)) =
      1 - (if #(gens C X) = 1 then 1 else 0)/2 := by
    split
    · next x => norm_num [x]
    next x =>
      have := gen_pos C X
      have z : (2:ℝ) ≤ #(gens C X) := by
        exact_mod_cast (show 2 ≤ #(gens C X) by omega)
      rw [min_eq_left (by linarith)]
      norm_num
  unfold height singles
  simp only [e,sum_sub_distrib,← sum_div,← sum_filter,sum_const,nsmul_eq_mul,mul_one]


lemma omission_half (p : C ⊆ V.powerset) :
    2*MinimumShadow.cost C + #(singles C) ≤ (#(domain C):ℝ) := by
  have f (X : Finset α) (x : X ∈ C) :
      2*omissions #(gens C X) + (if #(gens C X) = 1 then (1:ℝ) else 0)
      ≤ #(gens C X) := by
    split
    · next e => simp [e,omissions]
    have u : #(gens C X) ≤ 2^#V := by
      rw [← card_powerset]
      exact card_le_card fun _ y =>
        mem_powerset.mpr ((mem_gens.mp y).1.trans (mem_powerset.mp (p x)))
    have q := MinimumShadow.line #V _ 1 u (gen_pos ..)
    norm_num at q
    linarith only [q]
  have t := sum_le_sum f
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    ← Nat.cast_sum,volume] at t
  exact t

theorem dual_half (p : B ⊆ V.powerset) (c : Joined B) :
    2*MinimumShadow.cost (dual V B) + #(FullRows.inside V B) ≤ (#(cone V B):ℝ) := by
  have t := omission_half (dual_cube V B)
  rwa [number_singles p c,ClassAverage.opposite p c] at t

end Frankl.DenseLimit
