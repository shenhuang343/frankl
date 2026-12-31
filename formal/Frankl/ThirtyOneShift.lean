module

public import Frankl.ThirtyOneRegular

/-!
# Keeping both estimates through the cap and truncation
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

lemma shift_series (p : Series V f 4 r) (j : α) (a : r ≤ c+b) (v : r ≤ c+7*b) :
    Series (V.erase j) (fun i => f i-b) 3 c := by
  intro S w lo hi
  have u := p S (w.trans (erase_subset ..)) lo (by omega)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  rcases show #S = 1 ∨ #S = 2 ∨ #S = 3 by omega with z|z|z <;>
    norm_num [z] at u ⊢ <;> linarith only [u,a,v]

variable (p : Allocated V j g q L B₀ μ A₀ U₀ h d e s T x m l)
include p

lemma Allocated.capped_slices (hi : i ∈ V.erase j) (y : q i = 23/24) :
    A₀ i-(-17*A₀ j/24) ≤ -(41/48*(h-m-15/64-A₀ j))/3 ∧
    A₀ i-17*(2*(h-d)-(31/64-h+m)-3*A₀ j)/48 ≤ -(29/24*(h-m-15/64-A₀ j))/3 := by
  have b := p.r_bound p.here
  have a := p.z_bound p.here
  obtain ⟨c,v⟩ := p.tail hi y
  constructor
  · linarith only [a,b,c]
  rcases v with l|l <;> linarith only [a,b,c,l,p.base.drange.2.1]

theorem Allocated.restricted :
    Series (V.erase j) (fun i => A₀ i - (-17*A₀ j/24)) 3 (41/48*(h-m-15/64-A₀ j)) ∧
    Series (V.erase j) (fun i => A₀ i - 17*(2*(h-d)-(31/64-h+m)-3*A₀ j)/48)
      3 (29/24*(h-m-15/64-A₀ j)) := by
  rcases p.change p.here with y|y
  · obtain ⟨b,c⟩ := p.sliced _ y
    have z := p.r_bound p.here
    constructor
    · apply relax_series b (by linarith only [z]) (by decide)
      intro i hi
      by_cases v : q i = 23/24
      · exact Or.inr (p.capped_slices hi v).1
      left
      rw [p.other i hi,ite_eq_right v]
    apply relax_series c (by linarith only [z]) (by decide)
    intro i hi
    by_cases v : q i = 23/24
    · exact Or.inr (p.capped_slices hi v).2
    left
    rw [p.other i hi,ite_eq_right v]
  constructor
  · apply shift_series p.full_series <;> linarith only [y,p.small]
  apply shift_series p.full_series <;> linarith only [y,p.base.drange.2.1,p.rich]


end Frankl.NearQuarter
