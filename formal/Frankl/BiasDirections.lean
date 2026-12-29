module

public import Frankl.BiasAddition

/-!
# Generating arbitrary increments at a common scale
-/

@[expose] public section
namespace Frankl.SignedFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces AtomFC Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {z y : α → ℤ}

def high (V : Finset α) (i : α) := V.powerset.filter (i ∈ ·)

lemma high_stable (p : P ⊆ V.powerset) (i : α) : Stable P (high V i) := by
  have t (X) (x : X ∈ high V i) (Y) (y : Y ∈ V.powerset) : X ∪ Y ∈ high V i := by
    obtain ⟨a,b⟩ := mem_filter.mp x
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp a) (mem_powerset.mp y)),
      mem_union_left _ b⟩
  exact ⟨fun X x Y y => t X x Y (mem_filter.mp y).1,fun X x Y y => t X x Y (p y)⟩

lemma high_bias (hi : i ∈ V) (hj : j ∈ V) :
    2*bias (high V i) j = if j = i then 2^#V else 0 := by
  have f := high_face hi (fun X => if j ∈ X then (1:ℝ) else -1)
  rw [← sum_filter] at f
  change _ = 2*mark j (high V i) at f
  rw [← to_mark] at f
  by_cases e : j = i
  · subst j
    simp only [mem_insert_self,ite_true,sum_const,nsmul_eq_mul,mul_one,card_powerset] at f
    rw [ite_eq_left rfl]
    exact_mod_cast f.symm
  simp only [mem_insert,e,false_or] at f
  change mark j V.powerset = _ at f
  rw [cube_mark hj] at f
  rw [ite_eq_right e]
  exact_mod_cast f.symm

theorem positive_steps [Infinite α] (p : P ⊆ V.powerset) (g : ∀ i ∈ V, 0 ≤ z i) :
    Adds V P (fun i => 2^#V * z i) := by
  have a (i) (_ : i ∈ V) : Adds V P (fun j => 2 * bias (high V i) j) :=
    (test (B:=high V i) (filter_subset ..) (high_stable p i)).mul 2
  refine (Adds.sum (w:=fun i j => ((z i).toNat:ℤ) * (2 * bias (high V i) j))
    V (fun i hi => (a i hi).mul _)).congr fun j hj => ?_
  rw [sum_eq_single_of_mem j hj]
  · rw [high_bias hj hj,ite_eq_left rfl,Int.toNat_of_nonneg (g j hj),mul_comm]
  intro i hi n
  rw [high_bias hi hj,ite_eq_right (Ne.symm n),mul_zero]

omit [DecidableEq α] in
lemma dominate (g : ∀ i ∈ V, y i < 0) (z : α → ℤ) :
    ∃ m : ℕ, ∀ i ∈ V, (m:ℤ)*y i ≤ z i := by
  refine ⟨∑ i ∈ V, (z i).natAbs,fun i hi => ?_⟩
  have a := single_le_sum (s:=V) (f:=fun j => (z j).natAbs) (fun _ _ => Nat.zero_le _) hi
  have r : y i ≤ -1 := by have := g i hi;omega
  exact (mul_le_mul_of_nonneg_left r (Int.natCast_nonneg _)).trans (by rw [mul_neg_one];omega)

theorem all_scaled [Infinite α] (p : P ⊆ V.powerset) (d : ¬ FC V P) (z : α → ℤ) :
    Adds V P (fun i => 2^#V * z i) := by
  unfold FC at d
  push Not at d
  obtain ⟨H,c,a,f⟩ := d
  have g : ∀ i ∈ V, bias H i < 0 := by
    intro i hi
    unfold bias
    have := f i hi
    omega
  obtain ⟨m,v⟩ := dominate g z
  have r (i) (hi : i ∈ V) : 0 ≤ z i - (m:ℤ) * bias H i := sub_nonneg.mpr (v i hi)
  refine ((((from_extension p a c).mul m).mul (2^#V)).add (positive_steps p r)).congr
    fun _ _ => ?_
  push_cast
  ring

lemma Adds.invert {n : ℕ} (a : Adds V P z) (u : 0 < n)
    (b : Adds V P (fun i => (n:ℤ)*(-z i))) : Adds V P (fun i => -z i) := by
  refine (b.add (a.mul (n-1))).congr fun _ _ => ?_
  rw [Nat.cast_sub u,Nat.cast_one]
  ring

theorem Adds.neg [Infinite α] (a : Adds V P z) (p : P ⊆ V.powerset) (d : ¬ FC V P) :
    Adds V P (fun i => -z i) :=
  a.invert (n:=2^#V) (by positivity) (by push_cast;exact all_scaled p d _)


end Frankl.SignedFC
