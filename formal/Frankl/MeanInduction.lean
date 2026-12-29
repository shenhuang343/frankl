module

public import Frankl.MeanIncrement

/-!
# Induction including the exceptional six-row lower face
-/

@[expose] public section
namespace Frankl.SharpMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


theorem split_bill (rule : FaceRule α) (cl : Joined A) (red : Reduces A)
    (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (j : Stable A B) (small : 3*#(cone V B) ≤ 2^#V) (d : Controls V A B)
    (hi : 9 ≤ #A+#B) (low : 27/8*((#A:ℝ)+#B) ≤ 2^#V)
    (ih : 5 ≤ #A → bill #A ≤ 2*AverageGap.mass A) :
    bill (#A+#B) ≤ 2*(AverageGap.mass A+AverageGap.mass B+#B) := by
  rw [bill,rate,ite_eq_right (by omega : #A+#B ≠ 6),Nat.cast_add]
  rcases le_or_gt #A 4 with y|y
  · exact short_lower (by exact_mod_cast y) (by exact_mod_cast hi)
      (CountAll.short cl red y) (ClassAverage.direct p j.1 small (by omega))
  have v := ih y
  unfold bill rate at v
  by_cases z : #A = 6
  · rw [ite_eq_left z] at v
    have c : (#A:ℝ) = 6 := by exact_mod_cast z
    have b : 3 ≤ (#B:ℝ) := by exact_mod_cast (show 3 ≤ #B by omega)
    have k := upper_increment rule a p j small d low
      (r:=343/100) (Or.inr ⟨rfl,by linarith only [c,b]⟩)
    rw [c] at k v ⊢
    linarith only [v,k,cost_after_six b]
  rw [ite_eq_right z] at v
  have k := upper_increment rule a p j small d low (r:=171/50) (Or.inl rfl)
  linarith only [v,k]

theorem inside (rule : FaceRule α) (cl : Joined P) (r : Reduces P) (V : Finset α)
    (m : 5 ≤ #(P ∩ V.powerset)) :
    bill #(P ∩ V.powerset) ≤ 2*AverageGap.mass (P ∩ V.powerset) := by
  have c := closed_part cl V
  have g := downward r (inter_subset_left (s₁:=P) (s₂:=V.powerset))
  rcases le_or_gt #(P ∩ V.powerset) 8 with t|t
  · exact initial_score c g m t
  rcases le_or_gt #V 5 with u|u
  · exact low_count c g inter_subset_right u t
  rcases le_total (2^#V) (27/4*(#(P ∩ V.powerset):ℝ)) with y|y
  · exact dense_mass rule cl r V u y
  obtain ⟨i,h,b,z⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have ih := inside rule cl r (V.erase i)
  have e := stack_identity P (notMem_erase i V)
  rw [insert_erase h] at e
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have p : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  rw [e,stack_size (notMem_erase i V) a p] at y t ⊢
  rw [Nat.cast_add,← card_erase_add_one h,pow_succ] at y
  rw [mass_stack (notMem_erase i V) a p]
  exact split_bill rule (closed_part cl _) (downward r inter_subset_left)
    a p (stable_face cl i _) b.le z t (by linarith only [y]) ih
termination_by #V
decreasing_by exact card_erase_lt_of_mem h

theorem full_bill (rule : FaceRule α) (cl : Joined P) (r : Reduces P) (m : 5 ≤ #P) :
    bill #P ≤ 2*AverageGap.mass P := by
  have h : P ⊆ (P.biUnion id).powerset := fun X x =>
    mem_powerset.mpr fun _ y => mem_biUnion.mpr ⟨X,x,y⟩
  have s := inside rule cl r (P.biUnion id)
  rw [inter_eq_left.mpr h] at s
  exact s m

theorem uniform_bill (rule : FaceRule α) (cl : Joined P) (r : Reduces P) (m : 5 ≤ #P) :
    (#P:ℝ)*lg #P+(5-lg 3)*#P ≤ 2*AverageGap.mass P := by
  refine le_trans ?_ (full_bill rule cl r m)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold rate
  split
  · exact le_rfl
  linarith only [precise.1]

lemma strict_six (cl : Joined P) (f : Strict P) (m : #P = 6) :
    48 ≤ 2*AverageGap.mass P := by
  obtain ⟨X,x,s⟩ := top_row cl (by omega)
  have e := top_cost (fun _ => fails_stop cl f) x
  rw [m] at e
  norm_num at e
  have g : ∑ i ∈ X, degree P i ≤ ∑ _i ∈ X, 2 :=
    sum_le_sum (fun i _ => by have := f i; omega)
  rw [sum_const,smul_eq_mul,incidence s] at g
  have z : AverageGap.mass P ≤ (#X:ℝ)*2 := by
    rw [← CountAll.whole_weight]
    exact_mod_cast g
  linarith only [z,e]

end Frankl.SharpMean
