module

public import Frankl.LevelIncrement

/-!
# The mean size inequality above Reimer by eight fifths
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma initial (cl : Joined A) (r : Reduces A) (lo : 5 ≤ #A) (hi : #A ≤ 7) :
    need #A ≤ 2*AverageGap.mass A := by
  obtain ⟨X,x,top⟩ := exists_max_image A card (card_pos.mp (by omega))
  have sub : A ⊆ X.powerset := by
    intro Y y
    have e := eq_of_subset_of_card_le subset_union_left (top _ (cl _ x _ y))
    exact mem_powerset.mpr (e.symm ▸ (subset_union_right : Y ⊆ X ∪ Y))
  rcases le_or_gt #X 6 with h|h
  · have t := discrete cl r X
    rw [inter_eq_left.mpr sub] at t
    rw [← CountAll.whole_weight]
    exact low_dimension t h lo
  have k := all_small_rows r (erase_subset X A)
  have n : (#(A.erase X):ℝ)+1 = #A := by exact_mod_cast card_erase_add_one x
  have v : (#A:ℝ) ≤ 7 := by exact_mod_cast hi
  apply short_chord (by exact_mod_cast lo) (by linarith only [v])
  unfold AverageGap.mass at *
  rw [← add_sum_erase _ _ x]
  linarith only [n,k,v,show 7 ≤ (#X:ℝ) by exact_mod_cast h]

lemma short_step {a b x y : ℝ} (u : a ≤ 4) (v : 8 ≤ a+b)
    (cost : a*lg a+4*(a-1) ≤ 2*x) (price : b*(lg b/2+1+lg 3/2) ≤ y) :
    need (a+b) ≤ 2*(x+y+b) := by
  have p : 0 < a+b := by linarith
  have e := mul_le_mul_of_nonneg_left (unit (b/(a+b))) p.le
  rw [scaled_h p] at e
  unfold need
  have t := mul_le_mul_of_nonneg_right precise.1 (show 0 ≤ b by linarith)
  linarith only [u,v,cost,price,e,t]

lemma step (cl : Joined A) (r : Reduces A) (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (j : Stable A B) (s : 3*#(cone V B) ≤ 2^#V) (d : Controls V A B)
    (size : 8 ≤ (#A:ℝ)+#B) (lo : 8*((#A:ℝ)+#B) ≤ 2^#V)
    (ih : 5 ≤ #A → need #A ≤ 2*AverageGap.mass A) :
    need ((#A:ℝ)+#B) ≤ 2*(AverageGap.mass A+AverageGap.mass B+#B) := by
  rcases le_or_gt #A 4 with t|t
  · have h : (8:ℕ) ≤ #A+#B := by exact_mod_cast size
    exact short_step (by exact_mod_cast t) size (CountAll.short cl r t)
      (ClassAverage.direct p j.1 s (by omega))
  have b := LevelGap.increment a p j s d lo
  have y := ih t
  unfold need at *
  linarith only [b,y]

theorem internal (cl : Joined P) (r : Reduces P) (V : Finset α)
    (m : 5 ≤ #(P ∩ V.powerset)) :
    need #(P ∩ V.powerset) ≤ 2*AverageGap.mass (P ∩ V.powerset) := by
  have A := ConeGap.closed_part cl V
  have R := downward r (inter_subset_left (s₁:=P) (s₂:=V.powerset))
  rcases le_or_gt #(P ∩ V.powerset) 7 with y|y
  · exact initial A R m y
  have c := discrete cl r V
  rcases le_or_gt #V 6 with a|a
  · rw [← CountAll.whole_weight]
    exact low_dimension c a m
  rcases le_total (2^#V) (16*(#(P ∩ V.powerset):ℝ)) with high|low
  · rw [← CountAll.whole_weight]
    exact (LevelGap.dense (table c a) high).le
  have v : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,u,b,t⟩ := minimum r v
  have ih := internal cl r (V.erase i)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  have h : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have g : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  rw [eq,stack_size (notMem_erase i V) h g] at low y ⊢
  rw [Nat.cast_add,← card_erase_add_one u,pow_succ] at low
  rw [Nat.cast_add,mass_stack (notMem_erase i V) h g]
  exact step (closed_part cl _) (downward r inter_subset_left) h g (stable_face cl _ _) b.le t
    (by exact_mod_cast (show 8 ≤ #(P ∩ (V.erase i).powerset)+#(face₁ i (V.erase i) P) from y))
    (by linarith only [low]) ih
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

theorem full (cl : Joined P) (r : Reduces P) (m : 5 ≤ #P) :
    need #P ≤ 2*AverageGap.mass P := by
  have h : P ⊆ (P.biUnion id).powerset := fun X x =>
    mem_powerset.mpr fun _ y => mem_biUnion.mpr ⟨X,x,y⟩
  have s := internal cl r (P.biUnion id)
  rw [inter_eq_left.mpr h] at s
  exact s m

end Frankl.LevelGap
