module

public import Frankl.PairTariff

/-!
# Normalizing and splitting the cost of a face
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ}

noncomputable def cash (V : Finset α) (P : CubeFamily α) (f : α → ℝ) :=
  dot V (QuarterFC.direction V P) f

lemma entries (V : Finset α) (P : CubeFamily α) :
    ∑ i ∈ V, QuarterFC.direction V P i = rim V P := by
  simp only [QuarterFC.direction,← sum_div,rim,FinerFC.total]

lemma entries_sq (V : Finset α) (P : CubeFamily α) :
    ∑ i ∈ V, (QuarterFC.direction V P i)^2 = square V P := by
  simp only [QuarterFC.direction,div_pow,← sum_div,square,second]

lemma positive (a : A ⊆ V.powerset) (r : Rising V A) (hi : i ∈ V) :
    0 ≤ QuarterFC.direction V A i := div_nonneg (mark_nonneg a r hi) (by positivity)

lemma floor_cash (a : A ⊆ V.powerset) (r : Rising V A)
    (l : ∀ i ∈ V, 18 ≤ f i) : 18*rim V A ≤ cash V A f := by
  rw [← entries,mul_sum]
  exact sum_le_sum fun i hi => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (l i hi) (positive a r hi)

lemma cash_nonneg (a : A ⊆ V.powerset) (r : Rising V A)
    (l : ∀ i ∈ V, 18 ≤ f i) : 0 ≤ cash V A f :=
  sum_nonneg fun i hi =>
    mul_nonneg (positive a r hi) (le_trans (by norm_num) (l i hi))

lemma linear_cash (a : A ⊆ V.powerset) (r : Rising V A)
    (l : ∀ i ∈ V, x+16*QuarterFC.direction V A i ≤ f i) :
    x*rim V A + 16*square V A ≤ cash V A f := by
  rw [← entries,← entries_sq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_left (l i hi) (positive a r hi)]

lemma up_level (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    QuarterFC.direction (insert i V) (stack i A B) i = (QuarterFC.level V B-QuarterFC.level V A)/2 := by
  rw [QuarterFC.direction,mark_stack o a b,card_insert_of_notMem o,pow_succ,
    QuarterFC.level,QuarterFC.level]
  ring

lemma own_level (p : P ⊆ V.powerset) (hi : i ∈ V) :
    QuarterFC.level (V.erase i) (face₀ (V.erase i) P) =
      QuarterFC.level V P - QuarterFC.direction V P i ∧
    QuarterFC.level (V.erase i) (face₁ i (V.erase i) P) =
      QuarterFC.level V P + QuarterFC.direction V P i := by
  have o := notMem_erase i V
  have a : face₀ (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  have b : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  have g := size_split o a b
  have h := up_level o a b
  have u := EdgeStability.split o (show P ⊆ (insert i (V.erase i)).powerset by rwa [insert_erase hi])
  rw [insert_erase hi,← u] at g h
  constructor <;> linarith only [g,h]

lemma cash_split (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (f : α → ℝ) :
    cash (insert i V) (stack i A B) f =
    ((QuarterFC.level V B - QuarterFC.level V A)*f i + cash V A f + cash V B f)/2 := by
  have e (j) (hj : j ∈ V) :
      QuarterFC.direction (insert i V) (stack i A B) j * f j =
        (QuarterFC.direction V A j * f j + QuarterFC.direction V B j * f j)/2 := by
    rw [QuarterFC.direction,other_mark o a b j hj,card_insert_of_notMem o,pow_succ,QuarterFC.direction,QuarterFC.direction]
    ring
  rw [cash,dot,sum_insert o,up_level o a b,sum_congr rfl e,← sum_div,sum_add_distrib]
  unfold cash dot
  ring

end Frankl.PairFC
