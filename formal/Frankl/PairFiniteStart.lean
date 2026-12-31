module

public import Frankl.PairResidualCase
public import Frankl.PairCriterion

/-!
# The fixed-pair tests at density 27/32
-/

@[expose] public section
namespace Frankl.PairFinite
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

structure Base (V : Finset α) (A : CubeFamily α) : Prop where
  fit : A ⊆ V.powerset
  allowance : lack V A ≤ 5/32
  small : #V ≤ 9

lemma Base.short (e : Base V A) : Capped V A (1/3) := by
  intro i hi
  have h : 0 ≤ lack (V.erase i) (face₀ (V.erase i) A) := (lack_bounds (filter_subset ..)).1
  linarith only [lower_total e.fit hi,e.allowance,h]

structure Case (V : Finset α) (A : CubeFamily α) (f : α → ℝ) (D : CubeFamily α)
    (U : Finset α) : Prop extends Violation V A f D, Base V A where
  support : Support V D U

theorem obtain_case (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (e : Base V A)
    (fail : ¬FC (insert p (insert q V)) (together p q A)) :
    ∃ f D U, Case V A f D U := by
  obtain ⟨f,w⟩ := greatest_capped e.short
  by_contra! h
  apply fail
  have b : Dual V A f 75 := by
    refine ⟨e.fit,by norm_num,fun i hi => le_trans (by norm_num) (w.floor e.short start_floor i hi),
      ?_,?_⟩
    · intro D x d
      by_contra! z
      obtain ⟨R,v⟩ := violation_exists e.short w x d z
      obtain ⟨U,u⟩ := support_exists v.cut
      exact h f R U ⟨v,e,u⟩
    intro i hi D a d
    have k := w.good i hi D ⟨a,d⟩
    unfold lack at k
    linarith only [k]
  exact b.sufficient op oq pq (short_of_missed e.short)

lemma Case.big (w : Case V A f D U) : lack V D ≤ 5/32 :=
  (lack_mono V w.above).trans w.allowance

lemma Case.cap (w : Case V A f D U) (hi : i ∈ V) :
    missed V A i ≤ 5/16-lack V D-imbalance V D i := by
  have a := lack_mono (V.erase i) (low_face_mono (V.erase i) w.above)
  rw [(sections w.cut.fit hi).1] at a
  linarith only [a,lower_total w.fit hi,w.allowance]

lemma Case.capped (w : Case V A f D U) (z : 5/16-lack V D ≤ b) : Capped V A b :=
  fun _ hi => (w.cap hi).trans ((sub_le_self _ (positive w.cut.fit w.cut.rises hi)).trans z)


end Frankl.PairFinite
