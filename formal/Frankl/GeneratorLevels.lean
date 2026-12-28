module

public import Frankl.LargeGap

/-!
# Generators of a union-closed family with small up-closure
-/

@[expose] public section
namespace Frankl.ClassAverage
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


open Classes

def domain (A : CubeFamily α) := A.biUnion (gens A)

@[simp] lemma mem_domain : X ∈ domain A ↔ ∃ Y ∈ A, X ∈ gens A Y := mem_biUnion

theorem volume (A : CubeFamily α) :
    ∑ X ∈ A, #(gens A X) = #(domain A) := by
  exact (card_biUnion (fun _ hx _ hy ne => disjoint_left.mpr
    fun _ a b => ne (gen_unique hx hy a b) :
      (↑A : Set (Finset α)).PairwiseDisjoint (gens A))).symm

lemma inside (a : A ⊆ V.powerset) : domain A ⊆ V.powerset := by
  intro X x
  obtain ⟨Y,y,h⟩ := mem_domain.mp x
  exact mem_powerset.mpr ((mem_gens.mp h).1.trans (mem_powerset.mp (a y)))

theorem opposite (p : P ⊆ V.powerset) (cl : Joined P) :
    #(domain (dual V P)) = #(cone V P) := by
  have a := inside (dual_cube V P)
  refine card_bij (fun y _ => V \ y) ?_ ?_ ?_
  · intro y h
    obtain ⟨Z,z,g⟩ := mem_domain.mp h
    obtain ⟨X,x,rfl⟩ := mem_image.mp z
    exact mem_cone.mpr ⟨sdiff_subset,X,x,subset_sdiff.mpr
      ⟨mem_powerset.mp (p x),(subset_sdiff.mp (mem_gens.mp g).1).2.symm⟩⟩
  · intro X x Y y e
    exact dual_inj a x y e
  intro y h
  obtain ⟨s,X,x,d⟩ := mem_cone.mp h
  refine ⟨V \ y,mem_domain.mpr ((dual_closed V cl).gen_exists
    ⟨V \ X,mem_image_of_mem _ x,sdiff_subset_sdiff Subset.rfl d⟩),?_⟩
  exact Finset.sdiff_sdiff_eq_self s

lemma decreasing (c : Closed A) (s : X ⊆ Y) : w A Y ≤ w A X := by
  have u (Z : Finset α) : w A (Z ∪ X) ≤ w A X := by
    induction Z using Finset.induction_on with
    | empty => simp
    | @insert i Z _ ih =>
      rw [insert_union]
      exact (decreases c _ i).trans ih
  simpa only [union_eq_left.mpr s] using u Y

lemma bounded (A : CubeFamily α) (X : Finset α) : w A X ≤ 1 := by
  by_cases t : ∃ Z ∈ A, X ∈ gens A Z
  · obtain ⟨Z,z,h⟩ := t
    rw [value z h]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by exact_mod_cast gen_pos A Z) |>.trans (by norm_num)
  rw [absent t]
  norm_num

lemma upper_level (c : Closed A) {t : ℝ} (s : 0 < t) :
    IsIdeal V (V.powerset.filter fun X => t ≤ w A X) ∧
    (V.powerset.filter fun X => t ≤ w A X) ⊆ domain A := by
  constructor
  · intro X x
    obtain ⟨d,h⟩ := mem_filter.mp x
    exact ⟨mem_powerset.mp d, fun Y a =>
      mem_filter.mpr ⟨mem_powerset.mpr (a.trans (mem_powerset.mp d)),h.trans (decreasing c a)⟩⟩
  intro X x
  apply mem_domain.mpr
  by_contra z
  have := (mem_filter.mp x).2
  rw [absent z] at this
  exact s.not_ge this




/-- Lower bounds on the edge boundary per vertex at every possible positive level. -/
def Expansion (n h k : ℕ) := ∀ j ≤ h, k*j + 2*Frankl.F j ≤ n*j

theorem levels {k : ℕ} (c : Closed A) (p : Expansion #V #(domain A) k) :
    ∑ Y ∈ V.powerset, w A Y * (k + 2*(#Y:ℝ) - #V) ≤ 0 := by
  have z := integrate_levels V.powerset (w A) (fun Y => k + 2*(#Y:ℝ) - #V)
    (fun Y _ => nonneg A Y) (fun Y _ => bounded A Y)
    (by norm_num) (by norm_num : (0:ℝ) ≤ 0)
  rw [mul_zero] at z
  apply z
  intro t s _
  obtain ⟨h,a⟩ := upper_level (V:=V) c s
  have d := p _ (card_le_card a)
  have e := Nat.add_le_add_left (Nat.mul_le_mul_left 2 h.total_size)
    (k * #(V.powerset.filter fun Y => t ≤ w A Y))
  have g := e.trans d
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,sub_nonpos,mul_comm _ (k:ℝ),mul_comm _ (#V:ℝ)]
  exact_mod_cast g

theorem small_levels {n h : ℕ} (s : 3*h ≤ 2^n) : Expansion n h 2 :=
  fun j d => (StopProfile.simultaneous n j).1 (by omega)


end Frankl.ClassAverage
