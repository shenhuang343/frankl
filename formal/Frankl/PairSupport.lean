module

public import Frankl.PairFill

/-!
# Restricting the missing rows to the coordinates that occur in them
-/

@[expose] public section
namespace Frankl.PairOpt
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

lemma missing_count (a : D ⊆ V.powerset) :
    (#(V.powerset \ D) : ℝ) = lack V D*2^#V := by
  rw [DenseFC.counts a,lack,QuarterFC.level,sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)]

lemma missing_mark (a : D ⊆ V.powerset) (hi : i ∈ V) :
    mark i (V.powerset \ D) = -mark i D := by
  have h : mark i (V.powerset \ D) + mark i D = mark i V.powerset :=
    sum_sdiff a
  rw [cube_mark hi] at h
  exact eq_neg_of_add_eq_zero_left h

lemma full_of_zero (a : D ⊆ V.powerset) (e : lack V D = 0) : D = V.powerset := by
  have z := missing_count a
  rw [e,zero_mul] at z
  have g : #(V.powerset \ D) = 0 := by exact_mod_cast z
  exact Subset.antisymm a (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp g))

lemma fixed_full (a : D ⊆ V.powerset) (hi : i ∈ V) (h : imbalance V D i = lack V D) :
    face₁ i (V.erase i) D = (V.erase i).powerset :=
  full_of_zero (filter_subset ..) (by rw [(sections a hi).2,h,sub_self])

lemma fixed_absent (a : D ⊆ V.powerset) (hi : i ∈ V) (h : imbalance V D i = lack V D)
    (y : Y ∈ V.powerset \ D) : i ∉ Y := by
  intro j
  obtain ⟨k,z⟩ := mem_sdiff.mp y
  have r : Y.erase i ∈ face₁ i (V.erase i) D := by
    rw [fixed_full a hi h]
    exact mem_powerset.mpr (erase_subset_erase i (mem_powerset.mp k))
  exact z (by simpa only [insert_erase j] using (mem_face₁.mp r).2)

structure Support (V : Finset α) (D : CubeFamily α) (U : Finset α) : Prop where
  sub : U ⊆ V
  active : ∀ i ∈ U, imbalance V D i < lack V D
  fixed : ∀ i ∈ V \ U, imbalance V D i = lack V D

lemma support_exists (d : Cut V D) : ∃ U, Support V D U := by
  classical
  refine ⟨V.filter fun i => imbalance V D i < lack V D,filter_subset ..,
    fun i hi => (mem_filter.mp hi).2,?_⟩
  intro i hi
  obtain ⟨h,b⟩ := mem_sdiff.mp hi
  exact le_antisymm (space_max d i h) (le_of_not_gt fun g => b (mem_filter.mpr ⟨h,g⟩))

lemma Support.same (p : Support V D U) (a : D ⊆ V.powerset) :
    V.powerset \ D = U.powerset \ face₀ U D := by
  ext Y
  constructor
  · intro y
    obtain ⟨k,e⟩ := mem_sdiff.mp y
    refine mem_sdiff.mpr ⟨mem_powerset.mpr ?_,fun h => e (mem_face₀.mp h).2⟩
    intro i hi
    have g := mem_powerset.mp k hi
    by_contra z
    exact fixed_absent a g (p.fixed i (mem_sdiff.mpr ⟨g,z⟩)) y hi
  intro y
  obtain ⟨k,e⟩ := mem_sdiff.mp y
  have l := mem_powerset.mp k
  exact mem_sdiff.mpr ⟨mem_powerset.mpr (l.trans p.sub),fun h => e (mem_face₀.mpr ⟨l,h⟩)⟩

lemma Support.cut (p : Support V D U) (d : Cut V D) : Cut U (face₀ U D) := by
  refine ⟨filter_subset ..,?_⟩
  intro X x i hi
  obtain ⟨h,g⟩ := mem_face₀.mp x
  exact mem_face₀.mpr ⟨insert_subset hi h,d.rises X g i (p.sub hi)⟩


end Frankl.PairOpt
