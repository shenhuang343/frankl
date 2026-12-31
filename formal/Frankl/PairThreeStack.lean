module

public import Frankl.PairThreeChoice

/-!
# Counting the two mandatory omissions before testing another coordinate
-/

@[expose] public section
namespace Frankl.PairThree
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

noncomputable def combined (V : Finset α) (D : CubeFamily α) (i : α) (E : CubeFamily α) :=
  stack i (face₀ (V.erase i) D) E

lemma Chosen.fit_stack (c : Chosen V A f D U i E) : combined V D i E ⊆ V.powerset := by
  have g := stack_fit i (split_low c.cut c.mem).fit c.tight.cut.fit
  rw [insert_erase c.mem] at g
  exact g

lemma Chosen.inside_stack (c : Chosen V A f D U i E) : A ⊆ combined V D i E := by
  apply (reassemble c.enough.fit c.mem).le.trans
  exact union_subset_union (low_face_mono _ c.above) (image_mono _ c.tight.contains)

lemma Chosen.stack_size (c : Chosen V A f D U i E) :
    2*lack V (combined V D i E) = (1-hole U D)/4+lack (V.erase i) E := by
  have g := split_lack (notMem_erase i V) (split_low c.cut c.mem).fit c.tight.cut.fit
  rw [insert_erase c.mem,(sections c.cut.fit c.mem).1,c.support.fixed i c.fixed] at g
  unfold combined
  linarith only [g,c.hole_size]

lemma Chosen.positive_mark (c : Chosen V A f D U i E) (hj : j ∈ V.erase i) :
    0 ≤ imbalance V (combined V D i E) j := by
  have a := split_low c.cut c.mem
  have b := c.tight.cut
  unfold imbalance QuarterFC.direction combined
  apply div_nonneg _ (by positivity)
  rw [other_mark (notMem_erase i V) a.fit b.fit j hj]
  exact add_nonneg (mark_nonneg a.fit a.rises hj) (mark_nonneg b.fit b.rises hj)

theorem Chosen.remaining (c : Chosen V A f D U i E) (hj : j ∈ V.erase i) :
    missed V A j + ((1-hole U D)/4+lack (V.erase i) E)/2 ≤ 159/512 := by
  have v := mem_of_mem_erase hj
  have a := (sections c.fit_stack v).1
  have d := lack_mono (V.erase j) (low_face_mono (V.erase j) c.inside_stack)
  linarith only [c.stack_size,c.positive_mark hj,lower_total c.enough.fit v,
    c.enough.small,a,d]

lemma Chosen.raise23 (c : Chosen V A f D U i E) : Capped V A (171/1000) := by
  intro j hj
  by_cases e : j = i
  · subst j
    linarith only [c.v_cap c.fixed,c.hole_bound]
  linarith only [c.remaining (mem_erase.mpr ⟨e,hj⟩),c.hole_bound,c.low]

lemma Chosen.raise47 (c : Chosen V A f D U i E) : Capped V A (9/56) := by
  intro j hj
  by_cases e : j = i
  · subst j
    linarith only [c.v_cap c.fixed,c.hole_bound]
  have g := c.tight.large c.less (c.weights.floor c.raise23 floor23) steep23
  linarith only [c.remaining (mem_erase.mpr ⟨e,hj⟩),c.hole_bound,g]

theorem Chosen.high_floor (c : Chosen V A f D U i E) : ∀ j ∈ V, 47/2 ≤ f j :=
  c.weights.floor c.raise47 floor47


end Frankl.PairThree
