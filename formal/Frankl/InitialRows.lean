module

public import Frankl.RoundedScores

/-!
# Five and six rows, and the remaining small dimensions
-/

@[expose] public section
namespace Frankl.CountAll
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Truncation WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

theorem top_size (cl : Joined A) (r : Reduces A) (m : 5 ≤ #A) :
    ∃ X ∈ A, 5 ≤ #X := by
  obtain ⟨X,x,top⟩ := exists_max_image A card (card_pos.mp (by omega))
  have sub : A ⊆ X.powerset := by
    intro Y y
    have e := eq_of_subset_of_card_le subset_union_left (top _ (cl _ x _ y))
    exact mem_powerset.mpr (e.symm ▸ (subset_union_right : Y ⊆ X ∪ Y))
  refine ⟨X,x,?_⟩
  have q := (discrete cl r X).count
  rw [inter_eq_left.mpr sub] at q
  by_contra! f
  have y := tiny (show #X ≤ 4 by omega)
  omega

theorem initial_mass (cl : Joined A) (r : Reduces A) (m : 5 ≤ #A) :
    3*(#A:ℝ)-1 ≤ mass A := by
  obtain ⟨X,x,g⟩ := top_size cl r m
  have k := all_small_rows r (erase_subset X A)
  have n : (#(A.erase X):ℝ)+1 = #A := by exact_mod_cast card_erase_add_one x
  unfold mass at *
  rw [← add_sum_erase _ _ x]
  linarith only [n,k,show 5 ≤ (#X:ℝ) by exact_mod_cast g]

lemma small_logs : lg 5 ≤ 5/2 ∧ lg 6 ≤ 13/5 ∧ lg 7 ≤ 17/6 := by
  have a := log_le_log (by positivity) (by norm_num : (5:ℝ)^2 ≤ 2^5)
  have b := log_le_log (by positivity) (by norm_num : (6:ℝ)^5 ≤ 2^13)
  have c := log_le_log (by positivity) (by norm_num : (7:ℝ)^6 ≤ 2^17)
  rw [log_pow,log_pow] at a b c
  push_cast at a b c
  unfold lg
  exact ⟨(div_le_iff₀ ln).mpr (by linarith only [a]),
    (div_le_iff₀ ln).mpr (by linarith only [b]),(div_le_iff₀ ln).mpr (by linarith only [c])⟩

noncomputable def required (m : ℝ) := m*lg m + 142/47*m

lemma initial (cl : Joined A) (r : Reduces A) (lo : 5 ≤ #A) (hi : #A ≤ 6) :
    required #A ≤ 2*mass A := by
  have e := initial_mass cl r lo
  unfold required
  rcases (show #A=5 ∨ #A=6 by omega) with g|g <;> rw [g] at e ⊢ <;> push_cast at e ⊢
  · linarith only [e,small_logs.1]
  linarith only [e,small_logs.2.1]

theorem seven_or_less {n m u : ℕ} (d : Discrete n m u) (small : n ≤ 7) (size : 7 ≤ m) :
    required m ≤ 2*u := by
  obtain ⟨a,b,c,e⟩ := low_dimensions d small size
  have h : 8*(m:ℝ) ≤ 2*u+15 := by exact_mod_cast b
  have j : 9*(m:ℝ) ≤ 2*u+27 := by exact_mod_cast c
  have k : 10*(m:ℝ) ≤ 2*u+48 := by exact_mod_cast e
  unfold required
  rcases eq_or_lt_of_le size with q|q
  · rw [← q] at h ⊢
    push_cast at h ⊢
    linarith only [h,small_logs.2.2]
  have bound : (m:ℝ) ≤ 40 := by exact_mod_cast a
  rcases le_total m 16 with p|p
  · have g := power_chord (k:=3) (b:=m) (by norm_num;exact_mod_cast q)
      (by norm_num;exact p)
    norm_num at g
    linarith only [h,g,bound]
  rcases le_total m 32 with v|v
  · have g := power_chord (k:=4) (b:=m) (by norm_num;exact p) (by norm_num;exact v)
    norm_num at g
    linarith only [j,g,bound]
  have g := power_chord (k:=5) (b:=m) (by norm_num;exact v) (by norm_num;linarith)
  norm_num at g
  linarith only [k,g,bound]

end Frankl.CountAll
