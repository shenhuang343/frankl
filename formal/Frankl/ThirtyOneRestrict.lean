module

public import Frankl.ThirtyOneLayers

/-!
# Two estimates after a second deletion
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}

lemma two_cols (p : Envelope V A F) (hj : j ∈ V) (hi : i ∈ V.erase j) :
    2*#(col (withoutCol A j) i) + 2*#(col A j) ≤ 2*#(col A i) + #(F j) := by
  have q : #(withoutCol (col A j) i) ≤ #(withoutCol (F j) i) :=
    card_le_card (filter_subset_filter _ (p.sub j hj))
  have a : col (col A i) j = col (col A j) i := by
    ext
    simp only [col,mem_filter,and_right_comm]
  have b : withoutCol (col A i) j = col (withoutCol A j) i := by
    ext
    simp only [col,withoutCol,mem_filter,and_right_comm]
  have r := col_withoutCol (col A i) j
  rw [a,b] at r
  have y := twice_without (p.inc j hj) (mem_of_mem_erase hi)
  have z := col_withoutCol (col A j) i
  omega

theorem rest_tilted (p : Envelope V A F) (hj : j ∈ V) (hi : i ∈ V.erase j)
    (D : CubeFamily α) (v : t ≤ QuarterFC.loss A F j) :
    tilted A F D i ≤ -17*t/24 + 41*QuarterFC.loss (withoutCol A j) (restAt F j) i/24 ∧
    tilted A F D i ≤ 17*(4*#(withoutCol D j)-#A-3*t)/48 +
      29*QuarterFC.loss (withoutCol A j) (restAt F j) i/12 := by
  have u := (Nat.cast_le (α:=ℝ)).mpr (two_cols p hj hi)
  push_cast at u
  have d : (2:ℝ) * #(restAt F j i) ≤ #(F i) := by
    exact_mod_cast twice_without (p.inc i (mem_of_mem_erase hi)) hj
  have a : (#(restAt F j i):ℝ) ≤ #(F i \ D) + (#(withoutCol D j):ℝ) := by
    exact_mod_cast outside_without (F i) D j
  have w : (#(col (withoutCol A j) i):ℝ) ≤ #(restAt F j i) := by
    exact_mod_cast card_le_card ((p.rest j).sub i hi)
  have z : (#(col A j):ℝ)+#(withoutCol A j)=#A := by exact_mod_cast col_withoutCol A j
  have b := loss_twice p hj
  unfold tilted QuarterFC.loss
  unfold QuarterFC.loss at v b
  constructor
  · linarith only [v,b,u,d,w,z,Nat.cast_nonneg (α:=ℝ) #(F i \ D)]
  linarith only [v,b,u,d,w,z,a]



lemma deleted_series (p : Lower V A F) (hj : j ∈ V) (v : t ≤ QuarterFC.loss A F j/2^#V) :
    Series (V.erase j) (fun i => 2*QuarterFC.loss (withoutCol A j) (restAt F j) i/2^#V)
      3 (1/4-QuarterFC.level V A-t) := by
  intro S w lo hi
  have m : (0:ℝ) < 2^#V := by positivity
  have r := loss_bound ((p.rest j).restrict w) lo (by omega) (p.small hj w hi)
  have a : (#A:ℝ)+t*2^#V ≤ 2*#(withoutCol A j) := by
    linarith only [loss_twice p.toEnvelope hj,(le_div_iff₀ m).mp v]
  rw [← sum_div,← mul_sum,QuarterFC.level]
  field_simp
  linarith only [r,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) #S)]

omit [DecidableEq α] in
lemma scale_series (p : Series V f n r) (y : 0 ≤ c) (z : ∀ i ∈ V, g i ≤ c*f i) :
    Series V g n (c*r) := by
  intro S w lo hi
  have a : ∑ i ∈ S, g i ≤ c * (∑ i ∈ S, f i) := by
    rw [mul_sum]
    exact sum_le_sum (fun _ e => z _ (w e))
  have u : 0 ≤ (2:ℝ)^#S-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left a u,mul_le_mul_of_nonneg_left (p S w lo hi) y]

theorem both_series (p : Lower V A F) (hj : j ∈ V) (D : CubeFamily α)
    (v : t ≤ QuarterFC.loss A F j/2^#V) :
    Series (V.erase j) (fun i => tilted A F D i/2^#V - (-17*t/24))
      3 (41/48*(1/4-QuarterFC.level V A-t)) ∧
    Series (V.erase j) (fun i => tilted A F D i/2^#V -
      17*(2*(QuarterFC.level V D-QuarterFC.direction V D j)-QuarterFC.level V A-3*t)/48)
      3 (29/24*(1/4-QuarterFC.level V A-t)) := by
  have m : (0:ℝ) < 2^#V := by positivity
  have a := deleted_series p hj v
  have q (i) (hi : i ∈ V.erase j) :=
    rest_tilted p.toEnvelope hj hi D ((le_div_iff₀ m).mp v)
  constructor
  · apply scale_series a (by norm_num)
    intro i hi
    field_simp
    linarith only [(q i hi).1]
  apply scale_series a (by norm_num)
  intro i hi
  have z := (q i hi).2
  rw [mark_without] at z
  unfold QuarterFC.level QuarterFC.direction
  field_simp
  linarith only [z]


end Frankl.NearQuarter
