module

public import Frankl.QuarterShort

/-!
# A strict lower bound for all families with at least ten rows
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b w y : ℝ}

lemma upper_seven : lg 7 ≤ 17/6 := by
  have h := log_le_log (by positivity) (by norm_num : (7:ℝ)^6 ≤ 2^17)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (div_le_iff₀ ln).mpr (by linarith only [h])

lemma price_six : lg 6 ≤ 1+317/200 := by
  have h := log_dyadic 1
  norm_num at h
  rw [show (6:ℝ)=2*3 by norm_num,log_prod (by norm_num) (by norm_num),h]
  exact add_le_add_right SharpMean.log_three _

lemma cost_nine : lg 9 ≤ 317/100 := by
  rw [show (9:ℝ)=3*3 by norm_num,log_prod (by norm_num) (by norm_num)]
  linarith only [SharpMean.log_three]

lemma few (small : a ≤ 4) (large : 10 ≤ a+b)
    (lo : a*lg a+4*(a-1) ≤ 2*y) (hi : b*(lg b/2+1+lg 3/2) ≤ w) :
    (a+b)*lg (a+b)+7/2*(a+b) < 2*(y+w+b) := by
  have p : 0 < a+b := by linarith
  have t := mul_le_mul_of_nonneg_left (unit (b/(a+b))) p.le
  rw [scaled_h p] at t
  linarith only [small,large,t,lo,hi,
    mul_le_mul_of_nonneg_right precise.1 (show 0 ≤ b by linarith)]

lemma after_small (cl : Joined A) (r : Reduces A)
    (small : 5 ≤ #A) (short : #A ≤ 9) (large : 10 ≤ (#A:ℝ)+b)
    (inc : ∀ c, Allow #A b c →
      ((#A:ℝ)+b)*lg (#A+b)-#A*lg #A+c*b ≤ 2*(w+b)) :
    ((#A:ℝ)+b)*lg (#A+b)+7/2*(#A+b) < 2*(AverageGap.mass A+w+b) := by
  have k := inc (3531/1000) (Or.inl rfl)
  have z := short_cost cl r short
  rcases (show #A=5 ∨ #A=6 ∨ #A=7 ∨ #A=8 ∨ #A=9 by omega) with e|e|e|e|e
  · rw [e] at k large ⊢
    push_cast at k large ⊢
    linarith only [k,large,five_cost cl r e,five_bounds.2]
  · have t := inc (73/20) (Or.inr ⟨rfl,by rw [e] at large ⊢;norm_num at large ⊢;linarith⟩)
    rw [e] at t z large ⊢
    push_cast at t z large ⊢
    linarith only [t,z,large,price_six]
  · have t := inc (73/20) (Or.inr ⟨rfl,by rw [e] at large ⊢;norm_num at large ⊢;linarith⟩)
    rw [e] at t z large ⊢
    push_cast at t z large ⊢
    linarith only [t,z,large,upper_seven]
  · have u := log_dyadic 3
    norm_num at u
    rw [e] at k z large ⊢
    push_cast at k z large ⊢
    linarith only [k,z,large,u]
  rw [e] at k z large ⊢
  push_cast at k z large ⊢
  linarith only [k,z,large,cost_nine]


theorem split_cost (rule : FaceRule α) (cl : Joined A) (red : Reduces A)
    (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (j : Stable A B) (small : 3*#(cone V B) ≤ 2^#V) (d : Controls V A B)
    (hi : 10 ≤ #A+#B) (low : 4*((#A:ℝ)+#B) ≤ 2^#V)
    (ih : 10 ≤ #A → (#A:ℝ)*lg #A+7/2*#A < 2*AverageGap.mass A) :
    ((#A:ℝ)+#B)*lg (#A+#B)+7/2*(#A+#B) < 2*(AverageGap.mass A+AverageGap.mass B+#B) := by
  rcases le_or_gt #A 4 with y|y
  · exact few (by exact_mod_cast y) (by exact_mod_cast hi)
      (CountAll.short cl red y) (ClassAverage.direct p j.1 small (by omega))
  rcases le_or_gt #A 9 with t|t
  · exact after_small cl red y t (by exact_mod_cast hi)
      (fun _ => extra_rows rule a p j small d low)
  have k := extra_rows rule a p j small d low (r:=3531/1000) (Or.inl rfl)
  linarith only [ih t,k,show 0 ≤ (#B:ℝ) by positivity]

theorem restricted (rule : Rule α) (cl : Joined P) (r : Reduces P) (V : Finset α)
    (m : 10 ≤ #(P ∩ V.powerset)) :
    (#(P ∩ V.powerset):ℝ)*lg #(P ∩ V.powerset)+7/2*#(P ∩ V.powerset) <
      2*AverageGap.mass (P ∩ V.powerset) := by
  have y := counts cl r V m
  rcases y.eq_or_lt with e|e
  · exact dimension_six rule cl r V e.symm m
  rcases lt_or_ge (2^#V) (8*(#(P ∩ V.powerset):ℝ)) with y|y
  · exact large_dense rule cl r V e y
  obtain ⟨i,h,b,z⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have ih := restricted rule cl r (V.erase i)
  have e := stack_identity P (notMem_erase i V)
  rw [insert_erase h] at e
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have p : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  rw [e,stack_size (notMem_erase i V) a p] at y m ⊢
  rw [Nat.cast_add,← card_erase_add_one h,pow_succ] at y
  rw [Nat.cast_add,mass_stack (notMem_erase i V) a p]
  exact split_cost rule.plain (closed_part cl _) (downward r inter_subset_left)
    a p (stable_face cl i _) b.le z m (by linarith only [y]) ih
termination_by #V
decreasing_by exact card_erase_lt_of_mem h

theorem ten (rule : Rule α) (cl : Joined P) (r : Reduces P) (m : 10 ≤ #P) :
    (#P:ℝ)*lg #P+7/2*#P < 2*AverageGap.mass P := by
  have h : P ⊆ (P.biUnion id).powerset := fun X x =>
    mem_powerset.mpr fun _ y => mem_biUnion.mpr ⟨X,x,y⟩
  have s := restricted rule cl r (P.biUnion id)
  rw [inter_eq_left.mpr h] at s
  exact s m

theorem strict_total (rule : Rule α) (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) :
    (#P:ℝ)*lg #P+7/2*#P < 2*AverageGap.mass P := by
  rcases le_or_gt #P 9 with e|e
  · exact short_strict cl r m e
  exact ten rule cl (fun _ => fails_stop cl r) e

end Frankl.QuarterMean
