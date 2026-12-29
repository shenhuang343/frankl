module

public import Frankl.FourthLayers

/-!
# Subset estimates for upper closures on at most four directions
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {F : α → CubeFamily α}

def strata (S : Finset α) (F : α → CubeFamily α) (n : ℕ) :=
  ∑ i ∈ S, #(rows S (F i) n)

structure Envelope (S : Finset α) (A : CubeFamily α) (F : α → CubeFamily α) : Prop where
  inc : ∀ i ∈ S, Rising S (F i)
  atCol : ∀ i ∈ S, ∀ X ∈ F i, i ∈ X
  sub : ∀ i ∈ S, col A i ⊆ F i

lemma strata_inc (p : Envelope S A F) (n : ℕ) :
    #S * strata S F n ≤ n * strata S F n + n * strata S F (n+1) := by
  unfold strata
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i hi => layer_step (p.inc i hi) hi (p.atCol i hi) n

lemma strata_dom (p : Envelope S A F) (n : ℕ) :
    n * #(rows S A n) ≤ strata S F n := by
  rw [← col_rows]
  refine sum_le_sum fun i hi => card_le_card ?_
  intro X x
  obtain ⟨y,t⟩ := mem_filter.mp x
  obtain ⟨u,v⟩ := mem_filter.mp y
  exact mem_filter.mpr ⟨p.sub i hi (mem_filter.mpr ⟨u,t⟩),v⟩

lemma strata_total (S : Finset α) (F : α → CubeFamily α) :
    ∑ i ∈ S, #(F i) = ∑ n ∈ range (#S+1), strata S F n := by
  unfold strata
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (rows_total S (F i)).symm



lemma layers_four (a b : ℕ → ℕ) (r : ℕ) (lo : 1 ≤ r) (hi : r ≤ 4)
    (d : ∀ n, n * a n ≤ b n) (e : ∀ n, r * b n ≤ n * b n + n * b (n+1)) :
    r*2^r*(∑ n ∈ range (r+1), a n) ≤
      r*2^r*a 0 + (2^r-1)*((∑ n ∈ range (r+1), n*a n) + ∑ n ∈ range (r+1), b n) := by
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  have d4 := d 4
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with u|u|u|u <;>
    subst r <;> norm_num [sum_range_succ] at * <;> omega

theorem envelope_card (p : Envelope S A F) (lo : 1 ≤ #S) (hi : #S ≤ 4) :
    #S*2^#S*#A ≤ #S*2^#S*#(rows S A 0) +
      (2^#S-1)*((∑ i ∈ S, #(col A i)) + ∑ i ∈ S, #(F i)) := by
  rw [total_col,strata_total]
  have b := layers_four (fun n => #(rows S A n)) (strata S F)
    #S lo hi (strata_dom p) (strata_inc p)
  rwa [rows_total] at b



noncomputable def loss (A : CubeFamily α) (F : α → CubeFamily α) (i : α) : ℝ :=
  #A - (#(col A i):ℝ) - #(F i)

noncomputable def reduced (A : CubeFamily α) (F : α → CubeFamily α)
    (D : CubeFamily α) (i : α) : ℝ := loss A F i - #(F i \ D)

lemma loss_le (A : CubeFamily α) (F : α → CubeFamily α) (i : α) :
    loss A F i ≤ #A := by
  unfold loss
  linarith only [Nat.cast_nonneg (α:=ℝ) #(col A i),Nat.cast_nonneg (α:=ℝ) #(F i)]

lemma Envelope.restrict (p : Envelope S A F) (w : W ⊆ S) : Envelope W A F :=
  ⟨fun i hi X x j hj => p.inc i (w hi) X x j (w hj),fun i h => p.atCol i (w h),
    fun i hi => p.sub i (w hi)⟩

theorem loss_bound (p : Envelope S A F) (lo : 1 ≤ #S) (hi : #S ≤ 4) {a : ℝ}
    (z : (2:ℝ)^#S * #(rows S A 0) ≤ a) :
    ((2:ℝ)^#S-1)*(∑ i ∈ S, loss A F i) ≤ #S*(a - #A) := by
  have b := envelope_card p lo hi
  have e := Nat.cast_le (α:=ℝ) |>.mpr b
  have n : 1 ≤ (2:ℕ)^#S := Nat.one_le_two_pow
  rw [Nat.cast_add,Nat.cast_mul (2^#S-1),Nat.cast_sub n] at e
  push_cast at e
  simp only [loss,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [e, mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) #S)]

lemma reduced_le (A : CubeFamily α) (F : α → CubeFamily α) (D : CubeFamily α) (i : α) :
    reduced A F D i ≤ loss A F i := sub_le_self _ (Nat.cast_nonneg _)

theorem reduced_bound (p : Envelope S A F) (lo : 1 ≤ #S) (hi : #S ≤ 4) {a : ℝ}
    (z : (2:ℝ)^#S * #(rows S A 0) ≤ a) (D : CubeFamily α) :
    ((2:ℝ)^#S-1)*(∑ i ∈ S, reduced A F D i) ≤ #S*(a - #A) :=
  le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => reduced_le A F D _)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (loss_bound p lo hi z)


end Frankl.QuarterFC
