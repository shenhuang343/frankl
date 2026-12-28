module

public import Frankl.StopProfile

/-!
# Weights of generator classes

Every supported subset has the reciprocal of its class size as weight.
The weight decreases under inserting a coordinate. We also give the sum
of all edge differences on a cube, including edges leaving the support.
-/

@[expose] public section
noncomputable section
namespace Frankl.Classes
open Finset

variable {α : Type*} [DecidableEq α] {A : CubeFamily α}
variable {X Z y V : Finset α} {i : α}

def w (A : CubeFamily α) (y : Finset α) : ℝ :=
  ∑ X ∈ A, if y ∈ gens A X then 1/(#(gens A X):ℝ) else 0

lemma nonneg (A : CubeFamily α) (y : Finset α) : 0 ≤ w A y := by
  apply sum_nonneg
  intro X _
  split <;> positivity

lemma value (x : X ∈ A) (g : y ∈ gens A X) : w A y = 1/(#(gens A X):ℝ) := by
  rw [w, sum_eq_single_of_mem X x, ite_eq_left g]
  intro Z z ne
  exact ite_eq_right fun e => ne (gen_unique z x e g)

lemma absent (h : ¬ ∃ X ∈ A, y ∈ gens A X) : w A y = 0 := by
  exact sum_eq_zero fun X x => ite_eq_right fun e => h ⟨X,x,e⟩

lemma same (g : y ∈ gens A X) (hi : i ∈ X) : insert i y ∈ gens A X := by
  obtain ⟨a,b⟩ := mem_gens.mp g
  exact mem_gens.mpr ⟨insert_subset_iff.mpr ⟨hi,a⟩,
    fun Z z sub => b Z z (insert_subset_iff.mp sub).2⟩

theorem decreases (c : Closed A) (y : Finset α) (i : α) :
    w A (insert i y) ≤ w A y := by
  by_cases h : ∃ Z ∈ A, insert i y ∈ gens A Z
  · obtain ⟨Z,z,g⟩ := h
    obtain ⟨X,x,t⟩ := c.gen_exists ⟨Z,z,(insert_subset_iff.mp (mem_gens.mp g).1).2⟩
    by_cases hi : i ∈ X
    · rw [value x (same t hi),value x t]
    have a := (arrow_image_iff z x t hi).mpr g
    have b : #(gens A X) ≤ #(gens A Z) :=
      (single_le_sum (f:=fun D => #(gens A D)) (fun _ _ => Nat.zero_le _) a).trans
        (arrows_total z i)
    rw [value z g,value x t]
    exact one_div_le_one_div_of_le (by exact_mod_cast gen_pos A X) (by exact_mod_cast b)
  rw [absent h]
  exact nonneg _ _

theorem by_class (h : A ⊆ V.powerset) (f : Finset α → ℝ)
    (zero : ∀ y, (¬ ∃ X ∈ A, y ∈ gens A X) → f y = 0) :
    ∑ y ∈ V.powerset, f y = ∑ X ∈ A, ∑ y ∈ gens A X, f y := by
  have pair : (↑A : Set (Finset α)).PairwiseDisjoint (gens A) :=
    fun _ hx _ hz ne => disjoint_left.mpr fun _ u v => ne (gen_unique hx hz u v)
  have sub : A.biUnion (gens A) ⊆ V.powerset := by
    intro y hy
    obtain ⟨X,x,g⟩ := mem_biUnion.mp hy
    exact mem_powerset.mpr ((mem_gens.mp g).1.trans (mem_powerset.mp (h x)))
  rw [← sum_biUnion pair]
  exact (sum_subset sub fun y _ n => zero y fun a => n (mem_biUnion.mpr a)).symm

lemma high_face (hi : i ∈ V) (f : Finset α → ℝ) :
    ∑ y ∈ V.powerset, f (insert i y) =
      2 * ∑ y ∈ V.powerset, if i ∈ y then f y else 0 := by
  rw [← sum_filter, ← sum_filter_add_sum_filter_not V.powerset (fun y => i ∈ y)
    (fun y => f (insert i y)), two_mul]
  congr 1
  · exact sum_congr rfl fun y hy => by rw [insert_eq_of_mem (mem_filter.mp hy).2]
  refine sum_bij (fun y _ => insert i y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y h
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr
      ⟨hi,mem_powerset.mp (mem_filter.mp h).1⟩),mem_insert_self ..⟩
  · intro y h z g e
    have t := congrArg (fun a : Finset α => a.erase i) e
    simpa only [erase_insert (mem_filter.mp h).2,erase_insert (mem_filter.mp g).2] using t
  · intro z g
    refine ⟨z.erase i,mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset ..).trans (mem_powerset.mp (mem_filter.mp g).1)),notMem_erase i z⟩,?_⟩
    exact insert_erase (mem_filter.mp g).2

lemma count_mem (sub : y ⊆ V) (a : ℝ) :
    (∑ j ∈ V, if j ∈ y then a else 0) = #y * a := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul]

theorem variation (V : Finset α) (f : Finset α → ℝ) :
    ∑ i ∈ V, ∑ y ∈ V.powerset, (f y - f (insert i y)) =
      ∑ y ∈ V.powerset, ((#V:ℝ) - 2*#y) * f y := by
  calc
    _ = ∑ i ∈ V, ∑ y ∈ V.powerset, (f y - 2*(if i ∈ y then f y else 0)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_sub_distrib,sum_sub_distrib,high_face hi, mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      rw [sum_sub_distrib, ← mul_sum, count_mem (mem_powerset.mp hy),
        sum_const, nsmul_eq_mul]
      ring

end Frankl.Classes
