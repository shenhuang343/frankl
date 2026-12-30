module

public import Frankl.PairLowerHull
public import Frankl.PairWeightCap

/-!
# Counting the lower hull together with an auxiliary cut
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma stack_fit (i : α) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    stack i A B ⊆ (insert i V).powerset := by
  intro X x
  rcases mem_union.mp x with h|h
  · exact mem_powerset.mpr ((mem_powerset.mp (a h)).trans (subset_insert ..))
  obtain ⟨Y,y,rfl⟩ := mem_image.mp h
  exact mem_powerset.mpr (insert_subset_insert i (mem_powerset.mp (b y)))

lemma many_section (w : Many V A) (d : D ⊆ V.powerset) (a : A ⊆ D)
    (hj : j ∈ V) (t : 0 ≤ mark j D) :
    missed V A j + (1-QuarterFC.level V D) ≤ 79/256 := by
  have m := level_mono (V.erase j) (low_face_mono (V.erase j) a)
  have z : 0 ≤ QuarterFC.direction V D j := div_nonneg t (by positivity)
  obtain ⟨l,u⟩ := own_level w.fit hj
  unfold missed
  linarith only [l,u,z,m,(own_level d hj).1,w.density]

theorem combined_count (w : Many V A) (hi : i ∈ V) (d : Cut (V.erase i) D)
    (l : face₁ i (V.erase i) A ⊆ D) (hj : j ∈ V.erase i) :
    missed V A j + (missingLow V A i + (1-QuarterFC.level (V.erase i) D))/2 ≤ 79/256 := by
  let S := V.erase i
  let B := above S (face₀ S A)
  have b : Cut S B := above_cut ..
  have g : A ⊆ (insert i S).powerset := by unfold S;rw [insert_erase hi];exact w.fit
  have o : i ∉ S := notMem_erase i V
  have a : A ⊆ stack i B D := by
    have c : face₀ S A ⊆ B := above_intro (filter_subset ..)
    calc
      A = stack i (face₀ S A) (face₁ i S A) := EdgeStability.split o g
      _ ⊆ stack i B D := union_subset_union c (image_mono (insert i) l)
  have f := stack_fit i b.fit d.fit
  have e := size_split o b.fit d.fit
  have r := other_mark o b.fit d.fit j hj
  have h : 0 ≤ mark j (stack i B D) := by
    rw [r]
    exact add_nonneg (mark_nonneg b.fit b.rises hj) (mark_nonneg d.fit d.rises hj)
  have z : insert i S = V := insert_erase hi
  rw [z] at f e
  change missed V A j + (1-QuarterFC.level S B + (1-QuarterFC.level S D))/2 ≤ _
  linarith only [e,many_section w f a (mem_of_mem_erase hj) h]

end Frankl.PairClosure
