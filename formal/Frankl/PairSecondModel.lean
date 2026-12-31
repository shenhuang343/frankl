module

public import Frankl.PairSecondWeights

/-!
# A complete explicit classification on twelve to seventeen marks
-/

@[expose] public section
namespace Frankl.PairSecond
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour PairCounting PairAll

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

lemma Choice.count (c : Choice V U W) (a : 9 ≤ #V) (b : #V ≤ 14) :
    #(V.powerset \ upperPart V U W) = first #V := by
  apply Nat.cast_injective (R:=ℝ)
  rw [missing_count c.cut.fit,c.volume,stable_grid a b]

theorem pattern_iff (a : 10 ≤ #V) (b : #V ≤ 15) : Model V A ↔ Pattern V A := by
  refine ⟨fun h => needed h a b,?_⟩
  rintro ⟨i,h,U,u,k,W,w,e,J,j,r,rfl⟩
  have z := card_erase_add_one h
  have t : Choice (V.erase i) U W := ⟨u,k,w,e⟩
  exact ⟨i,h,J,j.trans u,r,_,t.cut,t.count (by omega) (by omega),t.test j r,rfl⟩

theorem explicit [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : 10 ≤ #V) (b : #V ≤ 15) :
    Pattern V A ↔ A ⊆ V.powerset ∧ #A = peak #V ∧
      ¬FC (insert p (insert q V)) (together p q A) := by
  rw [← PairAll.pure op oq pq,PairAll.Shape,ite_eq_right (by omega),pattern_iff a b]

theorem all_projections [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : 10 ≤ #V) (b : #V ≤ 15) :
    Pattern V A ↔ #A = peak #V ∧ ∃ P,
      ¬FC (insert p (insert q V)) P ∧ top p q V (unions P) = A := by
  rw [← PairAll.realizable op oq pq,PairAll.Shape,ite_eq_right (by omega),pattern_iff a b]

theorem fraction (a : 10 ≤ n) (b : n ≤ 15) :
    PairLimits.fraction n = 865/1024 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  rw [Nat.add_comm,PairLimits.fraction,PairSharp.recurrence (by omega : 2 ≤ k)]
  refine (PairLimits.ratio (by omega : 2 ≤ k)).trans ?_
  rw [PairLimits.lo,stable_grid (by omega) (by omega)]
  field_simp
  ring


end Frankl.PairSecond
