module

public import Frankl.PairShape

/-!
# Extracting a sufficient set of structural conditions from every extremal example
-/

@[expose] public section
namespace Frankl.PairMorphology
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma lo9 : PairLimits.lo 9 = 865/1024 := by
  have x : first 9 = 31 := by decide +kernel
  rw [PairLimits.lo,x]
  norm_num

omit [DecidableEq α] in
lemma AtLeast.enough (j : AtLeast V A) (a : A ⊆ V.powerset) (n : 10 ≤ #V) :
    Enough V A := by
  refine ⟨a,?_⟩
  have e : fraction 10 = 865/1024 := by
    unfold PairLimits.fraction
    rw [PairSharp.recurrence (n:=9) (by decide)]
    exact (PairLimits.ratio (n:=9) (by decide)).trans lo9
  rw [← e]
  apply le_trans (PairLimits.monotone n)
  unfold PairLimits.fraction QuarterFC.level
  rw [PairSharp.maximum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr j) (by positivity)

theorem extract (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (e : Enough V A)
    (fail : ¬FC (insert p (insert q V)) (together p q A)) :
    ∃ f D U i E, Chosen V A f D U i E := by
  obtain ⟨f,w⟩ := greatest_exists e
  by_contra! h
  apply fail
  have b : Dual V A f 75 := by
    refine ⟨e.fit,by norm_num,fun i hi => le_trans (by norm_num) (w.start e i hi),?_,?_⟩
    · intro D x d
      by_contra! z
      obtain ⟨R,v⟩ := witness_exists e w x d z
      obtain ⟨U,u⟩ := support_exists v.cut
      obtain ⟨i,E,c⟩ := Core.choose (show Core V A f R U from ⟨v,u⟩)
      exact h _ _ _ _ _ c
    intro i hi D a d
    have k := w.good i hi D ⟨a,d⟩
    unfold lack at k
    linarith only [k]
  exact b.sufficient op oq pq (PairSharp.short e)

def Model (V : Finset α) (A : CubeFamily α) : Prop :=
  ∃ i ∈ V, ∃ J ⊆ V.erase i, #J = 2 ∧
    ∃ E, Cut (V.erase i) E ∧ #((V.erase i).powerset \ E) = first #(V.erase i) ∧
      charge (V.erase i) J E < 100*lack (V.erase i) E ∧ A = gate i (V.erase i) J E

theorem model_of_failure (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : A ⊆ V.powerset) (n : 10 ≤ #V) (j : AtLeast V A)
    (fail : ¬FC (insert p (insert q V)) (together p q A)) :
    Model V A := by
  obtain ⟨_,_,_,_,_,c⟩ := extract op oq pq (j.enough a n) fail
  exact ⟨_,c.mem,_,sdiff_subset,c.two,_,c.tight.cut,missing_upper c j,strict_charge c j,shape c j⟩


end Frankl.PairMorphology
