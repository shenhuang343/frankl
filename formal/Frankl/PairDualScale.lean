module

public import Frankl.PairDualCuts

/-!
# Raising small weights and normalizing the two required coordinates
-/

@[expose] public section
namespace Frankl.PairCore
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}

noncomputable def scaled (p q : α) (f : α → ℝ) (m : ℝ) (i : α) :=
  if i=p ∨ i=q then 270 else max 135 (540/m*f i)

lemma scaled_at (op : p ∉ V) (oq : q ∉ V) (hi : i ∈ V) :
    scaled p q f m i = max 135 (540/m*f i) :=
  ite_eq_right fun h => h.elim (fun t => op (t ▸ hi)) (fun t => oq (t ▸ hi))

lemma scaled_min (op : p ∉ V) (oq : q ∉ V) (i) (hi : i ∈ V) :
    135 ≤ scaled p q f m i := by
  rw [scaled_at op oq hi]
  exact le_max_left ..

lemma Dual.scaled_max (v : Dual V A f m) (op : p ∉ V) (oq : q ∉ V) (i) (hi : i ∈ V) :
    scaled p q f m i ≤ 180 := by
  rw [scaled_at op oq hi,max_le_iff,div_mul_eq_mul_div,div_le_iff₀ v.mass]
  exact ⟨by norm_num,by linarith only [v.third hi]⟩

lemma cash_increase (op : p ∉ V) (oq : q ∉ V) (d : Cut V D) :
    540/m * cash V D f ≤ cash V D (scaled p q f m) := by
  rw [cash,cash,dot,dot,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [scaled_at op oq hi,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) (positive d.fit d.rises hi)

lemma Dual.scaled_principal (v : Dual V A f m) (op : p ∉ V) (oq : q ∉ V)
    (a : A ⊆ D) (d : Cut V D) :
    540*(1-QuarterFC.level V D) ≤ cash V D (scaled p q f m) := by
  have t : 0 ≤ 540/m := div_nonneg (by norm_num) v.mass.le
  have l := mul_le_mul_of_nonneg_left (v.principal a d) t
  rw [← mul_assoc,div_mul_cancel₀ _ v.mass.ne'] at l
  exact l.trans (cash_increase op oq d)

lemma Dual.scaled_other (v : Dual V A f m) (op : p ∉ V) (oq : q ∉ V)
    (hi : i ∈ V) (a : face₁ i (V.erase i) A ⊆ D) (d : Cut (V.erase i) D) :
    (4-QuarterFC.level (V.erase i) D)*(540/m*f i) ≤
      540*QuarterFC.level (V.erase i) D + cash (V.erase i) D (scaled p q f m) := by
  have t : 0 ≤ 540/m := div_nonneg (by norm_num) v.mass.le
  have l := mul_le_mul_of_nonneg_left (v.side hi a d) t
  have x : p ∉ V.erase i := fun h => op (mem_of_mem_erase h)
  have y : q ∉ V.erase i := fun h => oq (mem_of_mem_erase h)
  rw [mul_add,mul_left_comm _ (QuarterFC.level _ _) m,div_mul_cancel₀ _ v.mass.ne'] at l
  linarith only [l,cash_increase (f:=f) (m:=m) x y d]

end Frankl.PairCore
