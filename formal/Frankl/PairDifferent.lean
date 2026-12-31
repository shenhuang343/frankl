module

public import Frankl.PairLabels

/-!
# Different choices always give different labelled projections
-/

@[expose] public section
namespace Frankl.PairCounting
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

def make (V : Finset α) (x : Code α) :=
  gate x.1 (V.erase x.1) x.2.1 (touch (V.erase x.1) x.2.2)

lemma singleton_hit (w : W ⊆ V) : {i} ∈ touch V W ↔ i ∈ W := by
  constructor
  · intro h
    obtain ⟨_,k,v,t⟩ := touch_iff.mp h
    exact (mem_singleton.mp t) ▸ v
  intro b
  exact touch_iff.mpr ⟨singleton_subset_iff.mpr (w b),i,b,mem_singleton_self _⟩

lemma last_unique (u : U ⊆ V) (w : W ⊆ V) (h : touch V U = touch V W) : U = W := by
  ext i
  rw [← singleton_hit u,← singleton_hit w,h]

theorem distinct (a : 5 ≤ #V) (b : #V ≤ 9) :
    Set.InjOn (make V) (codes V) := by
  rintro ⟨i,J,W⟩ v ⟨j,K,U⟩ u e
  obtain ⟨h,⟨l,r⟩,p,t⟩ := codes_iff.mp v
  obtain ⟨m,⟨k,y⟩,q,z⟩ := codes_iff.mp u
  have x : Layout V (make V (i,J,W)) i J (touch (V.erase i) W) := touch_layout h l r p t b
  have g : Layout V (make V (j,K,U)) j K (touch (V.erase j) U) := touch_layout m k y q z b
  rw [e] at x
  obtain ⟨rfl,rfl,h₀⟩ := x.unique g a
  rw [last_unique p q h₀]

def examples (V : Finset α) := (codes V).image (make V)

lemma examples_iff : A ∈ examples V ↔ Form V A := by
  constructor
  · intro e
    obtain ⟨⟨i,J,W⟩,c,rfl⟩ := mem_image.mp e
    obtain ⟨h,⟨l,r⟩,p,t⟩ := codes_iff.mp c
    exact ⟨i,h,J,l,r,W,p,t,rfl⟩
  rintro ⟨i,h,J,l,r,W,p,t,rfl⟩
  exact mem_image.mpr ⟨(i,J,W),codes_iff.mpr ⟨h,⟨l,r⟩,p,t⟩,rfl⟩

theorem counted (a : 5 ≤ #V) (b : #V ≤ 9) :
    #(examples V) = #V*((#V-1).choose 2 * (#V-1).choose 4) := by
  rw [examples,card_image_of_injOn (distinct a b),number]


end Frankl.PairCounting
