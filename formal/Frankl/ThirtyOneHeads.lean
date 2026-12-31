module

public import Frankl.ThirtyOneMargin

/-!
# Weighted pair estimates in the two ranges of the largest direction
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

variable (p : Allocated V j g q L B₀ μ A₀ U₀ h d e s T x m l)
include p

theorem Allocated.smaller (r : d ≤ 5/16) :
    SmallHead h d e s m (A₀ j) (s/2+T-2*h*(1-h)) (dot V g A₀) := by
  refine ⟨p.base.medium (by linarith only [r]) p.range_s.1,?_,?_⟩
  · obtain ⟨i,hi,v⟩ := p.attained
    refine sum_second p.toPeak hi v (fun _ y => p.r_bound (mem_of_mem_erase y)) ?_
    linarith only [p.lower_pair hi,v]
  have a : ∀ i ∈ V.erase j, A₀ i ≤
      (-29*(31/64-h+m)/18+65/288+17*(h-d/2)/12-A₀ j)-(17/24)*g i := by
    intro i hi
    linarith only [p.lower_pair hi]
  linarith only [sum_peak p.toPeak p.base.second a]

theorem Allocated.bigger (r : 5/16 ≤ d) :
    BigHead h d s m l (A₀ j) (U₀ j) (s/2+T-2*h*(1-h)) (dot V g U₀) := by
  constructor
  · intro z
    have a : ∀ i ∈ V.erase j, U₀ i ≤ 3/4-d-2*U₀ j+3*l/2-1/2*g i := by
      intro i hi
      linarith only [(p.upper_two r z hi).1]
    linarith only [sum_peak p.toPeak p.base.second a]
  intro z
  have a : ∀ i ∈ V.erase j, U₀ i ≤
      3/4-d-U₀ j/2-3*(h-d-m+U₀ j)/4-1/2*g i := by
    intro i hi
    linarith only [(p.upper_two r z hi).2]
  linarith only [sum_peak p.toPeak p.base.second a]


end Frankl.NearQuarter
