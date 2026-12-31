module

public import Frankl.PairSplit992

/-!
# The imbalances of an increasing upper section at the second constant fraction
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

structure Narrow (V : Finset α) (E : CubeFamily α) : Prop where
  cut : Cut V E
  dim : #V ≤ 14
  size : lack V E = 31/512
  cost : 24*rim V E < 100*lack V E

lemma narrow_of_cost (a : 9 ≤ #V) (b : #V ≤ 14) (j : J ⊆ V) (d : Cut V E)
    (e : #(V.powerset \ E) = first #V)
    (p : charge V J E < 100*lack V E) : Narrow V E := by
  have n : 0 ≤ bonusSum V J E := sum_nonneg fun i hi => positive d.fit d.rises (j hi)
  have t := missing_count d.fit
  rw [e,stable_grid a b] at t
  exact ⟨d,b,(mul_right_cancel₀ (by positivity) t).symm,by unfold PairCore.charge at p; linarith only [n,p]⟩

lemma Narrow.units (d : Narrow V E) :
    lack V E*2^(13+1) = ((992:ℕ):ℝ) := by rw [d.size];norm_num

lemma Narrow.lower (d : Narrow V E) : 129/512 ≤ rim V E := by
  have g := (cut_profile d.cut d.dim d.units).2
  have s : edges 14 992 = 4128 := by unfold PairEnumeration.edges;rw [cost992];rfl
  rw [s] at g
  norm_num at g
  linarith only [g]

theorem Narrow.pattern (d : Narrow V E) (hi : i ∈ V) :
    imbalance V E i = 31/512 ∨ imbalance V E i = 1/512 ∨ imbalance V E i = 0 := by
  have u := split_high d.cut hi
  have v := split_low d.cut hi
  have r : #(V.erase i) ≤ 13 := by
    rw [card_erase_of_mem hi]
    have := d.dim
    omega
  obtain ⟨l,_,t,_⟩ := cut_scaled u r
  have g : rim V E*2^(13+1) < ((4134:ℕ):ℝ) := by
    norm_num
    linarith only [d.size,d.cost]
  have p : 0 ≤ imbalance V E i := positive d.cut.fit d.cut.rises hi
  have t' := t
  rw [(sections d.cut.fit hi).2] at t'
  obtain ⟨x,y,z⟩ := twice d.units t' p
  rw [← (sections d.cut.fit hi).1] at y
  have j := stack_rim (notMem_erase i V) v u
  rw [← reassemble d.cut.fit hi,insert_erase hi] at j
  have e := (split_price g j z (cut_profile u r t).2 (cut_profile v r y).2).1
  rcases positions x e with rfl|rfl|rfl
  · left
    norm_num at z
    linarith only [z]
  · right;left
    norm_num at z
    linarith only [z]
  · right;right
    norm_num at z
    linarith only [z]


end Frankl.PairSecond
