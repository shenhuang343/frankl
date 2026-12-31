module

public import Frankl.ThirtyOneUpper

/-!
# Inequalities before imposing the price cap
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

structure Terms (V : Finset α) (j : α) (g q L B₀ μ : α → ℝ)
    (h d x m l : ℝ) : Prop where
  ml : l ≤ m
  left : 0 ≤ l
  small : 0 ≤ 31/64-h+m
  rich : 31/128 ≤ h-m
  own : x ≤ 2*h+1/48-(7*m+17*l)/12
  ceiling : x ≤ 23/24
  floor : ∀ i ∈ V, 1/2 ≤ q i
  cost : ∀ i ∈ V, q i ≠ 23/24 → 1/2+1/192+g i-B₀ i-μ i ≤ q i
  bonus1 : q j ≠ 23/24 →
    1/2+1/192+d-B₀ j-μ j+5*(m-h+d+μ j-2*l)/12 ≤ q j
  bonus2 : q j ≠ 23/24 →
    1/2+1/192+d-B₀ j-μ j+5*(m-h+d-μ j)/12 ≤ q j
  mass : ∀ i ∈ V, L i ≤ 31/64-h+m
  rebate : ∀ i ∈ V, B₀ i ≤ L i
  series : Series V L 4 (h-m-15/64)
  sliced : ∀ t ≤ L j,
    Series (V.erase j) (fun i => B₀ i - (-17*t/24)) 3 (41/48*(h-m-15/64-t)) ∧
    Series (V.erase j) (fun i => B₀ i - 17*(2*(h-d)-(31/64-h+m)-3*t)/48)
      3 (29/24*(h-m-15/64-t))
  paired : ∀ i ∈ V.erase j, B₀ j+B₀ i ≤
    -29*(31/64-h+m)/18 + 65/288 + 17*(h-(d+g i)/2)/12
  joint : ∀ S ⊆ V, ∑ i ∈ S, (μ i-l) ≤ m-l
  above : μ j ≤ l+(h-d)/2
  below : -(1/2) ≤ μ j
  pair : ∀ i ∈ V.erase j,
    μ i ≤ 3/4-d-g i/2-2*μ j+3*l/2 ∧
    μ i ≤ 3/4-d-g i/2-μ j/2-3*(h-d-m+μ j)/4

structure Shortfall (V : Finset α) (j : α) (g q L B₀ μ : α → ℝ)
    (h d e s T x m l : ℝ) : Prop extends
    Shape V j g h d e s T, Terms V j g q L B₀ μ h d x m l where
  failed : dot V g q < x*(1-h)

structure Counts (V : Finset α) (A C D R : CubeFamily α) (F G : α → CubeFamily α)
    (q : α → ℝ) (x : ℝ) : Prop where
  low : Lower V A F
  up : Upper V C R D G
  fit : D ⊆ V.powerset
  counted : (#A:ℝ)+#C = 31*(2:ℝ)^#V/64
  rich : 31*(2:ℝ)^#V/128 ≤ #C
  own : x ≤ (7*QuarterFC.level V C + 17*QuarterFC.level V R)/12 + 1/48
  ceiling : x ≤ 23/24
  floor : ∀ i ∈ V, 1/2 ≤ q i
  charge : ∀ i ∈ V, q i ≠ 23/24 →
    (7*((#(col A i):ℝ)+#(col C i))+17*((#(F i):ℝ)+#(F i \ D)+#(G i)))/12 ≤
      (q i-1/48)*2^#V


end Frankl.NearQuarter
