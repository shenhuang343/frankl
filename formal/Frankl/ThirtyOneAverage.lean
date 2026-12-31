module

public import Frankl.ThirtyOneSteps

/-!
# Two choices of scale for the remaining directions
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

def Shrink (V : Finset α) (j : α) (g : α → ℝ) (d s r : ℝ) : Prop :=
  ∀ (f : α → ℝ) (b c : ℝ), Series (V.erase j) (fun i => f i-b) 3 c →
    dot V g f ≤ d*f j+(s-d)*b+r*c

lemma shrink_many (p : Peak V j g d e s) (u : 0 < k) (v : k ≤ 3) (l : k*e ≤ s-d) :
    Shrink V j g d s ((s-d)/((2:ℝ)^k-1)) := by
  intro f b c z
  have t := p.rest_weight.many (k:=k) (by
    have := card_erase_add_one p.here
    have := p.size
    omega) u l (z.bound u v)
  rw [p.shift_dot f b]
  apply add_le_add le_rfl
  exact t.trans (le_of_eq (by ring))

lemma shrink_first (p : Peak V j g d e s)
    (v : 1*e ≤ s-d) (w : s-d ≤ 2*e) :
    Shrink V j g d s (firstScale d e s) := by
  intro f b c z
  have a := z.bound (k:=1) (by decide) (by decide)
  have t := z.bound (k:=2) (by decide) (by decide)
  have x := p.rest_weight.adjacent (k:=1) (by
    have := card_erase_add_one p.here
    have := p.size
    omega) (by norm_num; linarith only [v]) (by norm_num; linarith only [w]) a t
  norm_num at x
  rw [p.shift_dot f b]
  unfold dot firstScale
  linarith only [x]

lemma shrink_next (p : Peak V j g d e s)
    (v : 2*e ≤ s-d) (w : s-d ≤ 3*e) :
    Shrink V j g d s (nextScale d e s) := by
  intro f b c z
  have a := z.bound (k:=2) (by decide) (by decide)
  have t := z.bound (k:=3) (by decide) (by decide)
  have x := p.rest_weight.adjacent (k:=2) (by
    have := card_erase_add_one p.here
    have := p.size
    omega) (by norm_num; linarith only [v]) (by norm_num; linarith only [w]) a t
  norm_num at x
  rw [p.shift_dot f b]
  unfold dot nextScale
  linarith only [x]

variable (p : Allocated V j g q L B₀ μ A₀ U₀ h d e s T x m l)
include p

lemma Allocated.remainder (v : Shrink V j g d s r) :
    Remainder h d s m (A₀ j) (dot V g A₀) r := by
  obtain ⟨a,b⟩ := p.restricted
  exact ⟨by linarith only [v _ _ _ a],by linarith only [v _ _ _ b]⟩

lemma Allocated.average (u : 0 < k) (w : k ≤ 3) (l : k*e ≤ s-d) :
    Remainder h d s m (A₀ j) (dot V g A₀) ((s-d)/((2:ℝ)^k-1)) :=
  p.remainder (shrink_many p.toPeak u w l)


end Frankl.NearQuarter
