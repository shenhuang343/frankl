module

public import Frankl.PairChains

/-!
# Stable lifts of block tests and their exact integer biases
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def Region (V : Finset α) (P : CubeFamily α) (U : Finset α) :=
  U ⊆ V ∧ covered P ⊆ U ∧ ∀ X ∈ P, X ⊆ U → X ⊆ covered P

lemma Eligible.core (h : Eligible V P) : Region V P (covered P) :=
  ⟨covered_sub h.fit,Subset.rfl,fun _ _ x => x⟩

lemma Eligible.extra (h : Eligible V P) (hi : i ∈ leftOver V P) :
    Region V P (covered P ∪ {i}) := by
  refine ⟨union_subset h.core.1 (singleton_subset_iff.mpr (mem_sdiff.mp hi).1),
    subset_union_left,fun X x a => ?_⟩
  have w : X \ covered P ⊆ {i} := fun _ b =>
    (mem_union.mp (a (mem_sdiff.mp b).1)).resolve_left (mem_sdiff.mp b).2
  have y := h.criterion.1.project x
  by_contra z
  have e : X \ covered P ≠ ∅ := fun k => z (sdiff_eq_empty_iff_subset.mp k)
  obtain ⟨j,t⟩ := ne_empty_iff_nonempty.mp e
  have b : #(X \ covered P) ≤ 2 := (card_le_card w).trans (by simp)
  exact (mem_sdiff.mp t).2 (mem_covered.mpr ⟨_,y,b,t⟩)

lemma pad_inner (d : U ⊆ V) (a : A ⊆ U.powerset) (u : i ∈ U) :
    bias (padded U V A) i = bias A i := by
  have h := padded_mark d a u
  rw [← to_mark,← to_mark] at h
  exact_mod_cast h

lemma missed (a : A ⊆ U.powerset) (n : i ∉ U) : bias A i = -(#A:ℤ) := by
  have t : A.filter (i ∈ ·) = ∅ := by
    refine eq_empty_of_forall_notMem fun X x => ?_
    exact n (mem_powerset.mp (a (mem_filter.mp x).1) (mem_filter.mp x).2)
  simp [bias,t]

lemma bias_union (t : Disjoint A B) (i : α) : bias (A ∪ B) i = bias A i + bias B i := by
  have u : mark i (A ∪ B) = mark i A + mark i B := sum_union t
  rw [← to_mark,← to_mark,← to_mark] at u
  exact_mod_cast u

lemma pad_outer (d : U ⊆ V) (a : A ⊆ U.powerset) (u : i ∈ V) (n : i ∉ U) :
    bias (padded U V A) i = 2^#U - (#A:ℤ) := by
  have x := bias_union (disjoint_sdiff (s:=U.powerset) (t:=V.powerset)).symm i
  rw [sdiff_union_of_subset (powerset_mono.mpr d),cube_zero u,missed Subset.rfl n,
    card_powerset] at x
  rw [padded,bias_union (disjoint_sdiff.symm.mono_right a),missed a n]
  push_cast at x
  omega

lemma BlockTest.lift (a : BlockTest P U A) (h : Eligible V P) (b : Region V P U) :
    Stable P (padded U V A) := by
  have e := padded_fit b.1 a.fit
  refine ⟨fun X x Y y => padded_pair a.closed (mem_powerset.mp (e x)) (mem_powerset.mp (e y))
    (padded_inside x) (padded_inside y),fun X x Y y => ?_⟩
  by_cases r : X ∪ Y ⊆ U
  · have l : Y ⊆ U := subset_union_right.trans r
    have z := a.add X (padded_inside x (subset_union_left.trans r)) Y y (b.2.2 _ y l)
    rw [inter_eq_left.mpr l] at z
    exact mem_union_right _ z
  exact mem_union_left _ (mem_sdiff.mpr ⟨mem_powerset.mpr
    (union_subset (mem_powerset.mp (e x)) (mem_powerset.mp (h.fit y))),fun z => r (mem_powerset.mp z)⟩)

lemma BlockTest.inc [Infinite α] (a : BlockTest P U A) (h : Eligible V P)
    (b : Region V P U) : Adds V P (bias (padded U V A)) :=
  SignedFC.test (padded_fit b.1 a.fit) (a.lift h b)

lemma Balanced.lift_bias (a : Balanced P U A) (b : Region V P U) :
    Neutral P (bias (padded U V A)) := by
  intro i j m
  rw [pad_inner b.1 a.fit (b.2.1 m.first),pad_inner b.1 a.fit (b.2.1 m.symm.first)]
  exact a.match_sum _ (b.2.1 m.first) _ m

lemma Balanced.both [Infinite α] (a : Balanced P U A) (h : Eligible V P)
    (b : Region V P U) : BothWays V P (bias (padded U V A)) :=
  h.reversible (a.lift_bias b) (a.toBlockTest.inc h b)


end Frankl.NeutralFC
