module

public import Frankl.PairCapacity

/-!
# Combining the conditional prices into simultaneous inequalities
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

structure Quote (V : Finset α) (A : CubeFamily α) (f : α → ℝ)
    (g : ℝ → ℝ) (L β : ℝ) : Prop extends Plenty V A where
  cap : Capped V A β
  upper : β ≤ 1/3
  lower : 135 ≤ L
  floor : ∀ v, L ≤ g v
  ceiling : ∀ v, 0 ≤ v → g v ≤ 180
  down : ∀ {x y : ℝ}, x ≤ y → g y ≤ g x
  schedule : ∀ {x s}, Admissible x s → 0 ≤ x → x ≤ β →
    (3+x)*g x ≤ 540*(1-x)+L*s
  prices : ∀ i ∈ V, f i = g (missed V A i)

lemma Quote.min_price (q : Quote V A f g L β) (i) (hi : i ∈ V) : L ≤ f i := by
  rw [q.prices i hi]
  exact q.floor _

lemma Quote.remaining (q : Quote V A f g L β) (hi : i ∈ V)
    (l : face₁ i (V.erase i) A ⊆ D) (d : Cut (V.erase i) D) :
    let u := 1-QuarterFC.level (V.erase i) D
    u ≤ 1/3 ∧ (3+u)*f i ≤ 540*(1-u)+cash (V.erase i) D f := by
  let x := 1-QuarterFC.level (V.erase i) D
  have a : 0 ≤ x := sub_nonneg.mpr (level_between d.fit).2
  have b : x ≤ missed V A i := sub_le_sub_left (level_mono _ l) _
  have c := b.trans (q.cap i hi)
  have w := q.schedule d.profile a c
  have e := mul_le_mul_of_nonneg_left (q.down b) (show 0 ≤ 3+x by linarith only [a])
  have t := lower_sum d (L:=L) (f:=f) (fun j hj => q.min_price j (mem_of_mem_erase hj))
  refine ⟨c.trans q.upper,?_⟩
  rw [q.prices i hi]
  exact e.trans (w.trans (add_le_add_right t _))

theorem Quote.sufficient (q : Quote V A f g L β)
    (k : ∀ {D}, A ⊆ D → Cut V D → 540*(1-QuarterFC.level V D) ≤ cash V D f) :
    Recipe V A f where
  fit := q.fit
  minimum i hi := q.lower.trans (q.min_price i hi)
  maximum i hi := by
    rw [q.prices i hi]
    apply q.ceiling
    exact sub_nonneg.mpr (level_between (P:=face₁ i (V.erase i) A)
      (V:=V.erase i) (filter_subset ..)).2
  principal := k
  other := by intro i hi D l d; exact q.remaining hi l d

end Frankl.PairLimit
