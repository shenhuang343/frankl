module

public import Frankl.ThirdCone

/-!
# Small rows and the base of the internal induction
-/

@[expose] public section
namespace Frankl.ConeGap
open Finset LocalWeights AverageGap Real CommonBinary StoppedFibre

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Every nonempty subground admits a column with small internal upper family. -/
def Reduces (P : CubeFamily α) :=
  ∀ V : Finset α, V.Nonempty → ¬ Stops (P ∩ V.powerset) V

lemma three (r : Reduces P) (x : X ∈ P) (h : X.Nonempty) : 3 ≤ #X := by
  have f := r X h
  unfold Stops at f
  push Not at f
  obtain ⟨i,hi,s⟩ := f
  have b : 0 < #(SixTail.upper (P ∩ X.powerset) X i) := by
    exact card_pos.mpr (SixTail.active.mpr
      ⟨X,mem_inter.mpr ⟨x,mem_powerset.mpr Subset.rfl⟩,hi,Subset.rfl⟩)
  by_contra! n
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show #X ≤ 2 by omega)
  omega

lemma closed_part (cl : Joined P) (V : Finset α) : Joined (P ∩ V.powerset) := by
  intro X x Y y
  obtain ⟨a,b⟩ := mem_inter.mp x
  obtain ⟨c,d⟩ := mem_inter.mp y
  exact mem_inter.mpr ⟨cl _ a _ c,mem_powerset.mpr (union_subset
    (mem_powerset.mp b) (mem_powerset.mp d))⟩

lemma all_small_rows (r : Reduces P) (s : A ⊆ P) :
    3*(#A:ℝ)-3 ≤ mass A := by
  have m : 3 * #(A.erase ∅) ≤ ∑ X ∈ A.erase ∅, #X := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun X x => three r (s (mem_of_mem_erase x))
      (ne_empty_iff_nonempty.mp (ne_of_mem_erase x))
  have f := m.trans (sum_le_sum_of_subset (erase_subset ∅ A))
  have z : #A ≤ #(A.erase ∅)+1 := by
    by_cases u : ∅ ∈ A
    · rw [card_erase_of_mem u]; omega
    rw [erase_eq_of_notMem u]; omega
  have h : 3*(#A:ℝ) ≤ (∑ X ∈ A, (#X:ℝ)) + 3 := by
    exact_mod_cast (show 3*#A ≤ (∑ X ∈ A, #X) + 3 by omega)
  exact sub_le_iff_le_add.mpr h

lemma big_row (cl : Joined A) (r : Reduces P) (s : A ⊆ P) (m : 3 ≤ #A) :
    ∃ X ∈ A, 4 ≤ #X := by
  obtain ⟨X,x,top⟩ := exists_max_image A card (card_pos.mp (by omega))
  have main (Y : Finset α) (y : Y ∈ A) : Y ⊆ X := by
    have e := eq_of_subset_of_card_le subset_union_left (top _ (cl _ x _ y))
    exact e.symm ▸ (subset_union_right : Y ⊆ X ∪ Y)
  refine ⟨X,x,?_⟩
  by_contra! small
  have b : A ⊆ {X,∅} := by
    intro Y y
    by_cases u : Y.Nonempty
    · have v := three r (s y) u
      have t := eq_of_subset_of_card_le (main Y y) (by omega)
      simp [t]
    simp [not_nonempty_iff_eq_empty.mp u]
  have f := (card_le_card b).trans (card_insert_le _ _)
  rw [card_singleton] at f
  omega

theorem big_mass (cl : Joined A) (r : Reduces P) (s : A ⊆ P) (m : 3 ≤ #A) :
    3*(#A:ℝ)-2 ≤ mass A := by
  obtain ⟨X,x,g⟩ := big_row cl r s m
  have k := all_small_rows r ((erase_subset X A).trans s)
  have n : (#(A.erase X):ℝ)+1 = #A := by exact_mod_cast card_erase_add_one x
  unfold mass at *
  rw [← add_sum_erase _ _ x]
  linarith only [n,k,show 4 ≤ (#X:ℝ) by exact_mod_cast g]



/-- The intercept is chosen at the three-row chain with ranks 0, 3 and 4. -/
noncomputable def offset := 11 - 6*lg 3

noncomputable def goal (m : ℝ) := m*lg m/2 + delta*m + offset

lemma precise : 19/12 ≤ lg 3 ∧ lg 3 ≤ 8/5 := by
  have h := EdgeStability.rate_lower
  rw [EdgeStability.expression] at h
  refine ⟨by linarith,?_⟩
  have k := log_le_log (by positivity) (by norm_num : (3:ℝ)^5 ≤ 2^8)
  rw [log_pow,log_pow] at k
  push_cast at k
  exact (div_le_iff₀ ln).mpr (by linarith)

theorem offset_bounds : 7/5 ≤ offset ∧ offset ≤ 3/2 := by
  unfold offset
  constructor <;> linarith [precise.1,precise.2]

lemma base_case (cl : Joined A) (r : Reduces P) (s : A ⊆ P)
    (lo : 3 ≤ #A) (hi : #A ≤ 4) : goal #A ≤ mass A := by
  have b := big_mass cl r s lo
  apply le_trans _ b
  unfold goal offset delta
  rcases (show #A=3 ∨ #A=4 by omega) with t|t
  · rw [t]
    push_cast
    linarith
  have e : lg 4 = 2 := by have y := log_dyadic 2; norm_num at y; exact y
  rw [t]
  push_cast
  rw [e]
  linarith



lemma small_face (r : Reduces P) (s : A ⊆ P) (tiny : #A ≤ 2) :
    (#A:ℝ)*lg #A/2 + 2*(#A-1:ℝ) ≤ mass A := by
  have z := all_small_rows r s
  have p : 0 ≤ mass A := sum_nonneg (fun _ _ => by positivity)
  apply le_trans _ (max_le z p)
  rcases (show #A=0 ∨ #A=1 ∨ #A=2 by omega) with a|a|a
  · rw [a]; norm_num
  · rw [a]; norm_num [lg]
  rw [a]
  norm_num [lg,ln.ne']

lemma tiny_increment {a b w t : ℝ} (u : a ≤ 2) (v : 5 ≤ a+b)
    (cost : a*lg a/2 + 2*(a-1) ≤ w) (price : b*lg b/2+5*b/3 ≤ t) :
    goal (a+b) ≤ w+t+b := by
  have p : 0 < a+b := by linarith
  have e := mul_le_mul_of_nonneg_left (unit (b/(a+b))) p.le
  rw [scaled_h p] at e
  unfold goal
  linarith only [u,v,cost,price,e,offset_bounds.2,mul_le_mul_of_nonneg_right delta_bounds.2 p.le]


end Frankl.ConeGap
