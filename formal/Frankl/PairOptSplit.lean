module

public import Frankl.PairOptUpper

/-!
# The largest direction controls the moments on both sections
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

lemma nonempty_of_interior (d : Cut V D) (l : 0 < lack V D) (h : lack V D < 1) :
    V.Nonempty := by
  rcases V.eq_empty_or_nonempty with z|z
  · subst V
    rcases EdgeStability.tiny d.fit with rfl|rfl
    · norm_num [lack,QuarterFC.level] at h
    norm_num [lack,QuarterFC.level] at l
  exact z

structure Dominant (V : Finset α) (D : CubeFamily α) (i : α) : Prop where
  mem : i ∈ V
  bound : ∀ j ∈ V, imbalance V D j ≤ imbalance V D i

lemma dominant (d : Cut V D) (l : 0 < lack V D) (h : lack V D < 1) :
    ∃ i, Dominant V D i := by
  obtain ⟨i,k,v⟩ := exists_max_image V (imbalance V D) (nonempty_of_interior d l h)
  exact ⟨i,k,v⟩

lemma split_direction (a : D ⊆ V.powerset) (hi : i ∈ V) (hj : j ∈ V.erase i) :
    imbalance (V.erase i) (face₀ (V.erase i) D) j +
      imbalance (V.erase i) (face₁ i (V.erase i) D) j = 2*imbalance V D j := by
  have c := other_mark (notMem_erase i V)
    (show face₀ (V.erase i) D ⊆ (V.erase i).powerset from filter_subset ..)
    (show face₁ i (V.erase i) D ⊆ (V.erase i).powerset from filter_subset ..) j hj
  rw [← reassemble a hi] at c
  have cnt := card_insert_of_notMem (notMem_erase i V)
  rw [insert_erase hi] at cnt
  unfold imbalance QuarterFC.direction
  rw [c,cnt,pow_succ,← add_div]
  ring

lemma Dominant.lower (v : Dominant V D i) (d : Cut V D) (j) (hj : j ∈ V.erase i) :
    imbalance (V.erase i) (face₀ (V.erase i) D) j ≤ 2*imbalance V D i := by
  have e := split_high d v.mem
  have r : 0 ≤ imbalance (V.erase i) (face₁ i (V.erase i) D) j := positive e.fit e.rises hj
  linarith only [split_direction d.fit v.mem hj,v.bound j (mem_of_mem_erase hj),r]

theorem Dominant.divide (v : Dominant V D i) (d : Cut V D) :
    let u := lack V D
    let x := imbalance V D i
    ∃ r y, Admissible (u-x) r ∧ Admissible (u+x) y ∧ 0 ≤ y ∧
      rim V D = x+(r+y)/2 ∧ moment (u+x) y ≤ 2*x*y := by
  have a := split_low d v.mem
  have b := split_high d v.mem
  have g := stack_rim (notMem_erase i V) a b
  rw [← reassemble d.fit v.mem,insert_erase v.mem] at g
  have h := moment_upper a (v.lower d)
  rw [(sections d.fit v.mem).1] at h
  dsimp only
  refine ⟨_,_,?_,?_,total_pos a,g,h⟩
  · rw [← (sections d.fit v.mem).2]
    exact b.profile
  rw [← (sections d.fit v.mem).1]
  exact a.profile


end Frankl.PairOpt
