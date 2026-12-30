module

public import Frankl.PairOtherTests

/-!
# The main inequality on each of the three intervals
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma initial_clip (h : u ≤ 1/8) (b : d ≤ u) (a : u+d ≤ x) :
    120+240*u+240*d ≤ clip x :=
  le_min (by linarith only [b,h]) (by linarith only [a])

lemma later_clip (l : 1/8 ≤ u) (h : u ≤ 17/128) (b : d ≤ u)
    (c : 0 ≤ d) (a : u+d ≤ x) :
    u*(120+240*u)+240*(1/4-u)*d ≤ u*clip x := by
  have g : 0 ≤ u := by linarith only [l]
  rw [clip,mul_min_of_nonneg _ _ g,le_min_iff]
  constructor
  · linarith only [mul_nonneg (show 0 ≤ 1/4-u by linarith only [h]) (sub_nonneg.mpr b)]
  linarith only [mul_nonneg (sub_nonneg.mpr l) c,mul_nonneg g (sub_nonneg.mpr a)]

lemma Large.min (q : Large V A f) (i) (hi : i ∈ V) : 135 ≤ f i :=
  le_trans (by norm_num) (q.ordinary i hi)

lemma Large.principal (q : Large V A f) (a : A ⊆ D) (d : Cut V D)
    (r : 1-QuarterFC.level V D ≤ 19/128) :
    540*(1-QuarterFC.level V D) ≤ cash V D f := by
  have k := lower_sum d q.min
  rcases le_total (1-QuarterFC.level V D) (1/8) with c|c
  · apply low_bill d.profile c (moment_bound d) k
    exact lower_line_sum d fun i hi =>
      (initial_clip c (space_max d i hi) (hull_signal d a hi)).trans (q.clips i hi)
  rcases le_total (1-QuarterFC.level V D) (17/128) with e|e
  · apply clipped_bill d.profile c e (moment_bound d) k
    exact payment_total d.fit d.rises fun i hi =>
      (later_clip c e (space_max d i hi) (positive d.fit d.rises hi)
        (hull_signal d a hi)).trans
        (mul_le_mul_of_nonneg_left (q.clips i hi) (sub_nonneg.mpr (level_between d.fit).2))
  apply over_bill d.profile e r (moment_bound d) k
  refine lower_line_sum d fun i hi => ?_
  have b := q.room a d hi
  have u : missed V A i ≤ 45/256 := by
    linarith only [b,e,positive d.fit d.rises hi]
  exact le_trans (by linarith only [b]) (q.linear i hi u)

lemma Large.all_principal (q : Large V A f)
    (g : ∀ i ∈ V, 180-69*missed V A i ≤ f i) (a : A ⊆ D) (d : Cut V D) :
    540*(1-QuarterFC.level V D) ≤ cash V D f := by
  rcases le_total (1-QuarterFC.level V D) (19/128) with c|c
  · exact q.principal a d c
  apply final_bill d c (q.upper a) (lower_sum d q.min)
  exact lower_line_sum d fun i hi => le_trans (by linarith only [q.room a d hi]) (g i hi)

end Frankl.PairClosure
