module

public import Frankl.PairSharpDensity

/-!
# The maximal failure fraction converges to the construction limit
-/

@[expose] public section
namespace Frankl.PairSharp
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

theorem strict_max (h : Pure n k) : (k:ℝ)/2^n < target := by
  obtain ⟨V,p,q,A,rfl,op,oq,pq,a,_,rfl,g⟩ := h
  exact lt_of_not_ge fun b => g (at_target op oq pq ⟨a,b⟩)

theorem below (n : ℕ) : fraction n < target := strict_max (extremal n)

theorem limit_eq : optimum = target :=
  le_antisymm (ciSup_le fun n => (below n).le) gap_ends.1

theorem tends : Filter.Tendsto fraction Filter.atTop (nhds target) :=
  limit_eq ▸ peak_limit

lemma peak_le (n : ℕ) : peak n ≤ ⌊target*2^n⌋₊ :=
  Nat.le_floor ((div_lt_iff₀ (by positivity)).mp (strict_max (extremal n))).le

lemma target_bounds : 3/4 < target ∧ target < 1 := by
  constructor <;> linarith only [decimal.1,decimal.2]

lemma target_pos (n : ℕ) : 0 ≤ target * 2^n :=
  mul_nonneg (by linarith only [target_bounds.1]) (by positivity)

theorem sufficient (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : ⌊target * 2^#V⌋₊ < #(top p q V (unions P))) :
    FC (insert p (insert q V)) P := by
  apply prescribed op oq pq
  rw [QuarterFC.level,le_div_iff₀ (by positivity)]
  exact ((Nat.floor_lt (target_pos _)).mp a).le


end Frankl.PairSharp
