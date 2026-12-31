module

public import Frankl.PairMaximal

/-!
# For each coordinate some auxiliary test attains equality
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

structure Tight (V : Finset α) (A : CubeFamily α) (f : α → ℝ) (i : α) (D : CubeFamily α) :
    Prop extends Side V A i D where
  equality : (3+lack (V.erase i) D)*f i = 75*(1-lack (V.erase i) D)+cash (V.erase i) D f

theorem Greatest.tight (w : Greatest V A f) (hi : i ∈ V) : ∃ D, Tight V A f i D := by
  classical
  let S := ((V.erase i).powerset.powerset).filter (Side V A i)
  have n : S.Nonempty := ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,Side.top ..⟩⟩
  let val (D : CubeFamily α) :=
    (75*(1-lack (V.erase i) D)+cash (V.erase i) D f)/(3+lack (V.erase i) D)
  obtain ⟨D,h,r⟩ := exists_min_image S val n
  have a := (mem_filter.mp h).2
  refine ⟨D,a,le_antisymm (w.good i hi D a) ?_⟩
  rw [mul_comm _ (f i),← div_le_iff₀ a.denom]
  apply w.raise hi
  intro E e
  rw [mul_comm,← le_div_iff₀ e.denom]
  exact r E (mem_filter.mpr ⟨mem_powerset.mpr e.cut.fit,e⟩)

lemma Tight.shortfall (d : Tight V A f i D) :
    (3+lack (V.erase i) D)*(25-f i) = 100*lack (V.erase i) D-cash (V.erase i) D f := by
  linarith only [d.equality]

lemma Tight.shortfall_pos (d : Tight V A f i D) (h : f i < 25) :
    cash (V.erase i) D f < 100*lack (V.erase i) D := by
  have a := mul_pos d.denom (sub_pos.mpr h)
  rw [d.shortfall] at a
  exact sub_pos.mp a

lemma Side.cost (d : Side V A i D) (l : ∀ j ∈ V, L ≤ f j) :
    L*rim (V.erase i) D ≤ cash (V.erase i) D f :=
  lower_sum d.cut fun j hj => l j (mem_of_mem_erase hj)

def Steep (b L : ℝ) := ∀ ⦃t s : ℝ⦄, 0 ≤ t → t ≤ b → Admissible t s → 100*t ≤ L*s

lemma Tight.large (d : Tight V A f i D) (h : f i < 25)
    (l : ∀ j ∈ V, L ≤ f j) (a : Steep b L) : b < lack (V.erase i) D := by
  by_contra! x
  exact (d.shortfall_pos h).not_ge ((a d.pos x d.profile).trans (d.toSide.cost l))

lemma Greatest.ceiling (w : Greatest V A f) (hi : i ∈ V)
    (l : ∀ j ∈ V, L ≤ f j) (a : Steep b L) (e : missed V A i ≤ b) :
    f i = 25 := by
  obtain ⟨D,d⟩ := w.tight hi
  exact le_antisymm (w.upper hi) (le_of_not_gt fun h => (d.large h l a).not_ge (d.upper.trans e))


end Frankl.PairOpt
