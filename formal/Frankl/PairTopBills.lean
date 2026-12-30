module

public import Frankl.PairQuotes

/-!
# The principal inequalities in the regime of small conditional omissions
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma shift_price (v : ℝ) : ticket (v-3/128) ≤ high v := by
  rw [ticket,show 185-160*(v-3/128)=755/4-160*v by ring]
  exact max_le (le_trans (by norm_num) (high_min v)) (high_lower v)

lemma small_range (q : Quote V A f high (1647/10) (93/512))
    (a : A ⊆ D) (d : Cut V D) (h : 1-QuarterFC.level V D ≤ 9/64) :
    540*(1-QuarterFC.level V D) ≤ cash V D f := by
  have l (i) (hi : i ∈ V) : ticket (missed V A i-3/128) ≤ f i := by
    rw [q.prices i hi]
    exact shift_price _
  have e (i) (hi : i ∈ V) :
      missed V A i-3/128 ≤ 9/32-(1-QuarterFC.level V D)-QuarterFC.direction V D i := by
    linarith only [q.room a d hi]
  rcases le_total (1-QuarterFC.level V D) (1/8) with c|c
  · have k (i) (hi : i ∈ V) : 144 ≤ f i := le_trans (by norm_num) (q.min_price i hi)
    apply early_bill (sub_nonneg.mpr (level_between d.fit).2) c (cover_energy d) (lower_sum d k)
    exact lower_line_sum d (fun i hi => (early_weight c (space_max d i hi) (e i hi)).trans (l i hi))
  apply late_bill c h (cover_energy d) d.profile
  refine payment_total d.fit d.rises fun i hi => ?_
  exact (late_weight c h (space_max d i hi) (positive d.fit d.rises hi) (e i hi)).trans
    (mul_le_mul_of_nonneg_left (l i hi) (sub_nonneg.mpr (level_between d.fit).2))

theorem high_success (q : Quote V A f high (1647/10) (93/512)) : Recipe V A f := by
  apply q.sufficient
  intro D a d
  rcases le_total (1-QuarterFC.level V D) (9/64) with h|h
  · exact small_range q a d h
  apply large_bill d.profile h (q.toPlenty.upper a) ?_
  · refine lower_line_sum d fun i hi => ?_
    have b := q.room a d hi
    have v : missed V A i ≤ 1/6 := by
      linarith only [positive d.fit d.rises hi,b,h]
    rw [q.prices i hi]
    exact le_trans (by linarith only [b]) (high_slope v)
  rw [sub_sub_cancel]
  exact reflection d.fit d.rises

end Frankl.PairLimit
