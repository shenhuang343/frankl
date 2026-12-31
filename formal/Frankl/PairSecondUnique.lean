module

public import Frankl.PairSecondModel

/-!
# Recovering each coordinate set from the prescribed rows
-/

@[expose] public section
namespace Frankl.PairSecondList
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour PairCounting PairAll PairSecond

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

lemma singletons (c : Choice V U W) (h : i ∈ V) :
    {i} ∈ upperPart V U W ↔ i ∉ U := by
  rw [upper_iff c.inner,singleton_subset_iff,singleton_subset_iff]
  refine ⟨fun x y => ?_, fun e => ⟨h,fun z => (e z).elim⟩⟩
  have u := card_le_card (x.2 y)
  rw [card_singleton,c.five] at u
  omega

lemma recover (c : Choice V U W) (b : W ⊆ V) :
    W ∈ upperPart V U W :=
  (upper_iff c.inner).mpr ⟨b,fun _ => Subset.rfl⟩

lemma recovered (c : Choice V U W) (d : Choice V X Y)
    (z : upperPart V U W = upperPart V X Y) : U = X ∧ W = Y := by
  have e : U = X := by
    ext i
    by_cases h : i ∈ V
    · have t := singletons c h
      rw [z,singletons d h] at t
      exact not_iff_not.mp t.symm
    exact iff_of_false (fun m => h (c.sub m)) (fun m => h (d.sub m))
  subst X
  refine ⟨rfl,eq_of_subset_of_card_le ?_ (by rw [c.five,d.five])⟩
  have g := recover d (d.inner.trans d.sub)
  rw [← z] at g
  exact ((upper_iff c.inner).mp g).2 d.inner

lemma layout (a : 10 ≤ #V) (b : #V ≤ 15) (h : i ∈ V) (c : Choice (V.erase i) U W)
    (j : J ⊆ U) (k : #J = 2) :
    Layout V (gate i (V.erase i) J (upperPart (V.erase i) U W))
      i J (upperPart (V.erase i) U W) := by
  have g := card_erase_add_one h
  exact ⟨h,j.trans c.sub,k,c.cut,c.count (by omega) (by omega),rfl⟩


end Frankl.PairSecondList
