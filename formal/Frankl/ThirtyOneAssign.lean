module

public import Frankl.ThirtyOneRange

/-!
# Allocating contributions at the largest direction and all remaining directions
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

noncomputable def allowance (h d m : ℝ) :=
  if 5/16 ≤ d then min 0 (1/2-d/2-3*(h-d)/4-m/2) else 0

structure Allocated (V : Finset α) (j : α) (g q L B₀ μ A₀ U₀ : α → ℝ)
    (h d e s T x m l : ℝ) : Prop extends Shortfall V j g q L B₀ μ h d e s T x m l where
  main : A₀ j = max (-(17/96)) (if q j = 23/24 then d-29/64 else B₀ j)
  ownPart : U₀ j = if q j = 23/24 then 0 else μ j
  other : ∀ i ∈ V.erase j, A₀ i = if q i = 23/24 then g i-29/64-allowance h d m else B₀ i
  otherPart : ∀ i ∈ V.erase j, U₀ i = if q i = 23/24 then allowance h d m else μ i

lemma Shortfall.assign (p : Shortfall V j g q L B₀ μ h d e s T x m l) :
    ∃ A₀ U₀, Allocated V j g q L B₀ μ A₀ U₀ h d e s T x m l := by
  let t := max (-(17/96)) (if q j = 23/24 then d-29/64 else B₀ j)
  let u := if q j = 23/24 then 0 else μ j
  refine ⟨fun i => if i = j then t else if q i = 23/24 then g i-29/64-allowance h d m else B₀ i,
    fun i => if i = j then u else if q i = 23/24 then allowance h d m else μ i,
    p,ite_eq_left rfl,ite_eq_left rfl,fun i hi => ite_eq_right (mem_erase.mp hi).1,
    fun i hi => ite_eq_right (mem_erase.mp hi).1⟩

lemma allowance_le (h d m : ℝ) : allowance h d m ≤ 0 := by
  unfold allowance
  split
  · exact min_le_left ..
  exact le_rfl

variable (p : Allocated V j g q L B₀ μ A₀ U₀ h d e s T x m l)
include p

lemma Allocated.closed (a : q j = 23/24) : A₀ j ≤ -(5/64) := by
  rw [p.main,ite_eq_left a]
  have r : d < 3/8 := lt_of_not_ge fun b => p.large_unsaturated b a
  exact max_le (by norm_num) (by linarith only [r])

lemma Allocated.when_high (a : 0 ≤ A₀ j+1/32) : q j ≠ 23/24 ∧ A₀ j = B₀ j ∧ U₀ j = μ j := by
  have w : q j ≠ 23/24 := by
    intro b
    linarith only [a,p.closed b]
  refine ⟨w,?_,by rw [p.ownPart,ite_eq_right w]⟩
  have t := p.main
  rw [ite_eq_right w] at t
  rcases max_choice (-(17/96)) (B₀ j) with y|y
  · linarith only [a,t,y]
  exact t.trans y

lemma Allocated.tail (hi : i ∈ V.erase j) (v : q i = 23/24) :
    A₀ i ≤ -(1/8) ∧ (A₀ i ≤ -(13/64) ∨ 31/320 ≤ h-d) := by
  have o := p.base.pairwise i hi
  have b := p.base.largest i (mem_of_mem_erase hi)
  have z : g i ≤ 1/4 := by linarith only [o,b]
  rw [p.other i hi,ite_eq_left v,allowance]
  split
  next c =>
    rw [min_def]
    split
    next =>
      exact ⟨by linarith only [z],Or.inl (by linarith only [z])⟩
    next u =>
      refine ⟨by linarith only [p.rich,p.range_h.2,o,c],Or.inr ?_⟩
      linarith only [u,p.base.drange.2.2.2,p.rich]
  exact ⟨by linarith only [z],Or.inl (by linarith only [z])⟩


end Frankl.NearQuarter
