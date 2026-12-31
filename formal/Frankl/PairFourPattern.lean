module

public import Frankl.PairFiniteFork

/-!
# Every direction of the small exceptional section is fixed or balanced
-/

@[expose] public section
namespace Frankl.PairFour
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

def split16 (k : ℕ) : Bool :=
  decide (69 ≤ (16-2*k) + PairEnumeration.edges 7 k + PairEnumeration.edges 7 (16-k))

lemma split16_check : (List.range 7).all (fun j => split16 (j+1)) = true := by
  decide +kernel

lemma split16_bounds (h : 2*k ≤ 16)
    (e : (16-2*k)+PairEnumeration.edges 7 k + PairEnumeration.edges 7 (16-k) < 69) :
    k = 0 ∨ k = 8 := by
  by_contra! u
  have a := List.all_eq_true.mp split16_check (k-1) (List.mem_range.mpr (by omega))
  rw [show k-1+1=k by omega,split16,decide_eq_true_eq] at a
  omega

structure Small (V : Finset α) (E : CubeFamily α) : Prop where
  cut : Cut V E
  dim : #V ≤ 8
  size : lack V E = 1/16
  cost : 47/2*rim V E < 100*lack V E

theorem Small.pattern (b : Small V E) (hi : i ∈ V) :
    imbalance V E i = lack V E ∨ imbalance V E i = 0 := by
  have u := split_high b.cut hi
  have v := split_low b.cut hi
  have r : #(V.erase i) ≤ 7 := by
    rw [card_erase_of_mem hi]
    have := b.dim
    omega
  obtain ⟨l,_,t,_⟩ := cut_scaled u r
  have a : lack V E*2^(7+1) = ((16:ℕ):ℝ) := by rw [b.size];norm_num
  have g : rim V E*2^(7+1) < ((69:ℕ):ℝ) := by
    norm_num
    linarith only [b.size,b.cost]
  have p : 0 ≤ imbalance V E i := positive b.cut.fit b.cut.rises hi
  have t' := t
  rw [(sections b.cut.fit hi).2] at t'
  obtain ⟨x,y,z⟩ := PairEnumeration.twice a t' p
  rw [← (sections b.cut.fit hi).1] at y
  have j := stack_rim (notMem_erase i V) v u
  rw [← reassemble b.cut.fit hi,insert_erase hi] at j
  have e := (split_price g j z (cut_profile u r t).2 (cut_profile v r y).2).1
  rcases split16_bounds x e with h|h
  · left
    rw [h] at z
    norm_num at z
    linarith only [z,b.size]
  right
  rw [h] at z
  norm_num at z
  linarith only [z]


end Frankl.PairFour
