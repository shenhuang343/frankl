module

public import Frankl.PairSecondLabels

/-!
# Exact labelled counts on twelve to seventeen marks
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

def build (V : Finset α) (x : Label α) :=
  gate x.1 (V.erase x.1) x.2.2.2 (upperPart (V.erase x.1) x.2.1 x.2.2.1)

theorem unique (a : 10 ≤ #V) (b : #V ≤ 15) :
    Set.InjOn (build V) (labels V) := by
  rintro ⟨i,U,W,J⟩ u ⟨j,X,Y,Z⟩ v e
  obtain ⟨h,c,p,t⟩ := (labels_iff a).mp u
  obtain ⟨k,d,q,r⟩ := (labels_iff a).mp v
  have l : Layout V (build V (i,U,W,J)) i J (upperPart (V.erase i) U W) :=
    layout a b h c p t
  have g : Layout V (build V (j,X,Y,Z)) j Z (upperPart (V.erase j) X Y) :=
    layout a b k d q r
  rw [e] at l
  obtain ⟨rfl,rfl,w⟩ := l.unique g (by omega)
  obtain ⟨rfl,rfl⟩ := recovered c d w
  rfl

def projections (V : Finset α) := (labels V).image (build V)

lemma listed (a : 10 ≤ #V) :
    A ∈ projections V ↔ Pattern V A := by
  constructor
  · intro z
    obtain ⟨⟨i,U,W,J⟩,c,rfl⟩ := mem_image.mp z
    obtain ⟨h,t,j,e⟩ := (labels_iff a).mp c
    exact ⟨i,h,U,t.sub,t.four,W,t.inner,t.five,J,j,e,rfl⟩
  rintro ⟨i,h,U,u,k,W,w,s,J,j,t,rfl⟩
  exact mem_image.mpr ⟨(i,U,W,J),(labels_iff a).mpr ⟨h,⟨u,k,w,s⟩,j,t⟩,rfl⟩

theorem match_all [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : 10 ≤ #V) (b : #V ≤ 15) :
    A ∈ projections V ↔ #A = peak #V ∧ ∃ P,
      ¬FC (insert p (insert q V)) P ∧ top p q V (unions P) = A :=
  (listed a).trans (all_projections op oq pq a b)

theorem count (a : 10 ≤ #V) (b : #V ≤ 15) :
    #(projections V) = number #V := by
  rw [projections,card_image_of_injOn (unique a b),label_count a]


end Frankl.PairSecondList
