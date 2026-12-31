module

public import Frankl.PairSupport

/-!
# Exact changes in density, imbalances and weights on restriction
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

lemma Support.power (p : Support V D U) : (2:ℝ)^#V = 2^#(V \ U)*2^#U := by
  rw [← pow_add,card_sdiff_add_card_eq_card p.sub]

lemma Support.size (p : Support V D U) (d : Cut V D) :
    lack U (face₀ U D) = (2:ℝ)^#(V \ U)*lack V D := by
  have g := missing_count d.fit
  rw [p.same d.fit,missing_count (p.cut d).fit,p.power] at g
  apply mul_right_cancel₀ (show (2:ℝ)^#U ≠ 0 by positivity)
  rw [g]
  ring

lemma Support.direction (p : Support V D U) (d : Cut V D) (hi : i ∈ U) :
    imbalance U (face₀ U D) i = (2:ℝ)^#(V \ U)*imbalance V D i := by
  have g := missing_mark d.fit (p.sub hi)
  rw [p.same d.fit,missing_mark (p.cut d).fit hi,neg_inj] at g
  unfold imbalance QuarterFC.direction
  rw [g,p.power]
  field_simp

lemma Support.value (p : Support V D U) (d : Cut V D) (f : α → ℝ) :
    cash U (face₀ U D) f + lack U (face₀ U D)*(∑ i ∈ V \ U, f i) =
    (2:ℝ)^#(V \ U)*cash V D f := by
  let a := (2:ℝ)^#(V \ U)
  have h : ∑ i ∈ V \ U, imbalance V D i*f i =
      lack V D * (∑ i ∈ V \ U, f i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [p.fixed i hi]
  have l : cash U (face₀ U D) f = a * ∑ i ∈ U, imbalance V D i*f i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by
      change imbalance U (face₀ U D) i*f i = _
      rw [p.direction d hi,mul_assoc]
  have z := sum_sdiff p.sub (f:=fun i => imbalance V D i*f i)
  rw [h] at z
  change _ = _ * ∑ i ∈ V, imbalance V D i*f i
  rw [l,← z,p.size d]
  unfold a
  ring

lemma Violation.few (w : Violation V A f D) (p : Support V D U) : #(V \ U) ≤ 3 := by
  have a : (#(V \ U):ℝ)*lack V D ≤ rim V D := by
    rw [← entries,← nsmul_eq_mul,← sum_const]
    apply le_trans (b:=∑ i ∈ V \ U, imbalance V D i)
    · exact sum_le_sum fun i hi => (p.fixed i hi).ge
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun i hi _ => positive w.cut.fit w.cut.rises hi
  have t : (#(V \ U):ℝ) < 4 := lt_of_mul_lt_mul_right (a.trans_lt w.cost) w.nonzero.le
  have z : #(V \ U) < 4 := by exact_mod_cast t
  omega

theorem Violation.residual (w : Violation V A f D) (p : Support V D U) :
    cash U (face₀ U D) f < (75-∑ i ∈ V \ U, f i)*lack U (face₀ U D) := by
  have m := mul_lt_mul_of_pos_left w.fails (show (0:ℝ) < 2^#(V \ U) by positivity)
  rw [← p.value w.cut f] at m
  rw [p.size w.cut] at m ⊢
  linarith only [m]


end Frankl.PairOpt
