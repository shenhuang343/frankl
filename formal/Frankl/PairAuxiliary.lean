module

public import Frankl.PairAllowance

/-!
# The auxiliary constraints admit constant lower bounds
-/

@[expose] public section
namespace Frankl.PairOpt
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

structure Side (V : Finset α) (A : CubeFamily α) (i : α) (D : CubeFamily α) : Prop where
  contains : face₁ i (V.erase i) A ⊆ D
  cut : Cut (V.erase i) D

lemma Side.top (V : Finset α) (A : CubeFamily α) (i : α) :
    Side V A i (V.erase i).powerset := ⟨filter_subset ..,cut_cube _⟩

lemma Side.upper (d : Side V A i D) : lack (V.erase i) D ≤ missed V A i :=
  lack_mono _ d.contains

lemma Side.pos (d : Side V A i D) : 0 ≤ lack (V.erase i) D :=
  (lack_bounds d.cut.fit).1

lemma Side.denom (d : Side V A i D) : 0 < 3+lack (V.erase i) D := by
  linarith only [d.pos]

lemma Side.profile (d : Side V A i D) : Admissible (lack (V.erase i) D) (rim (V.erase i) D) :=
  d.cut.profile

def Feasible (V : Finset α) (A : CubeFamily α) (f : α → ℝ) :=
  ∀ i ∈ V, ∀ D, Side V A i D →
    (3+lack (V.erase i) D)*f i ≤ 75*(1-lack (V.erase i) D)+cash (V.erase i) D f

lemma Feasible.max (w : Feasible V A f) (hi : i ∈ V) : f i ≤ 25 := by
  have e := w i hi _ (Side.top ..)
  rw [lack_cube,cash_cube] at e
  linarith only [e]

def FloorBound (b L : ℝ) :=
  ∀ ⦃t s : ℝ⦄, 0 ≤ t → t ≤ b → Admissible t s → (3+t)*L ≤ 75*(1-t)+L*s

lemma constant_ok (l : Capped V A b) (h : FloorBound b L) :
    Feasible V A (fun _ => L) := by
  intro i hi D d
  apply (h d.pos (d.upper.trans (l i hi)) d.profile).trans
  exact add_le_add_right (lower_sum d.cut fun _ _ => le_rfl) _

theorem start_floor : FloorBound (1/3) (75/4) := by
  intro t s _ v p
  linarith only [v,p.small (by linarith only [v])]

lemma start_feasible (e : Capped V A (1/3)) : Feasible V A (fun _ => 75/4) :=
  constant_ok e start_floor

lemma Enough.third (e : Enough V A) : Capped V A (1/3) :=
  fun i hi => le_trans (e.capped i hi) (by norm_num)

lemma cash_mono (d : Cut V D) (h : ∀ i ∈ V, f i ≤ g₀ i) :
    cash V D f ≤ cash V D g₀ :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (positive d.fit d.rises hi)


end Frankl.PairOpt
