module

public import Frankl.MeanCriterion

/-!
# The exceptional count six and the first eight counts
-/

@[expose] public section
namespace Frankl.SharpMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Only the count six needs the lower constant. -/
noncomputable def rate (m : ℕ) := if m = 6 then 5-lg 3 else 171/50

noncomputable def bill (m : ℕ) := (m:ℝ)*lg m+rate m*m

lemma incidence (sub : P ⊆ S.powerset) : ∑ i ∈ S, degree P i = ∑ X ∈ P, #X := by
  simp only [degree,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro X x
  rw [← card_filter]
  exact congrArg card (show {i ∈ S | i ∈ X} = X by
    ext j
    exact mem_filter.trans (and_iff_right_of_imp fun j => mem_powerset.mp (sub x) j))

lemma top_row (cl : Joined P) (p : 0 < #P) : ∃ X ∈ P, P ⊆ X.powerset := by
  obtain ⟨X,x,t⟩ := exists_max_image P card (card_pos.mp p)
  refine ⟨X,x,?_⟩
  intro Y y
  have e := eq_of_subset_of_card_le subset_union_left (t _ (cl _ x _ y))
  exact mem_powerset.mpr (e.symm ▸ (subset_union_right : Y ⊆ X ∪ Y))

lemma top_cost (r : Reduces P) (x : X ∈ P) :
    (#X:ℝ)+3*(#P-2:ℝ) ≤ AverageGap.mass P := by
  have a := all_small_rows r (erase_subset X P)
  have c : (#(P.erase X):ℝ)+1 = #P := by exact_mod_cast card_erase_add_one x
  unfold AverageGap.mass at *
  rw [← add_sum_erase _ _ x]
  linarith only [a,c]

lemma five_cost (cl : Joined P) (r : Reduces P) (m : #P = 5) :
    15 ≤ AverageGap.mass P := by
  obtain ⟨X,x,sub⟩ := top_row cl (by omega)
  have n : 5 ≤ #X := by
    have c := (discrete cl r X).count
    rw [inter_eq_left.mpr sub,m] at c
    by_contra! k
    rcases (show #X=0 ∨ #X=1 ∨ #X=2 ∨ #X=3 ∨ #X=4 by omega) with u|u|u|u|u <;>
      rw [u] at c <;> revert c <;> decide
  by_cases h : ∀ i ∈ X, 3 ≤ degree P i
  · have e : ∑ i ∈ X, 3 ≤ ∑ i ∈ X, degree P i := sum_le_sum h
    rw [sum_const,smul_eq_mul,incidence sub] at e
    rw [← CountAll.whole_weight]
    exact_mod_cast (show 15 ≤ ∑ Y ∈ P, #Y by omega)
  push Not at h
  obtain ⟨i,u,d⟩ := h
  let A := {Y ∈ P | i ∉ Y}
  have c : Joined A := by
    intro Y y Z z
    obtain ⟨v,w⟩ := mem_filter.mp y
    obtain ⟨a,b⟩ := mem_filter.mp z
    exact mem_filter.mpr ⟨cl _ v _ a,fun t => (mem_union.mp t).elim w b⟩
  have t : 3 ≤ #A := by
    have e : degree P i + #A = #P := card_filter_add_card_filter_not (s:=P) (fun Y => i ∈ Y)
    omega
  obtain ⟨Y,y,big⟩ := big_row c r (filter_subset ..) t
  have f : Y ∈ P.erase X := mem_erase.mpr ⟨fun h => (mem_filter.mp y).2 (h.symm ▸ u),
    (mem_filter.mp y).1⟩
  have q := all_small_rows r ((erase_subset Y _).trans (erase_subset X P))
  have v : (#((P.erase X).erase Y):ℝ) = 3 := by
    have z := card_erase_add_one f
    have k := card_erase_add_one x
    exact_mod_cast (show #((P.erase X).erase Y) = 3 by omega)
  unfold AverageGap.mass at *
  rw [← add_sum_erase _ _ x,← add_sum_erase _ _ f]
  linarith only [v,q,show 5 ≤ (#X:ℝ) by exact_mod_cast n,
    show 4 ≤ (#Y:ℝ) by exact_mod_cast big]


set_option exponentiation.threshold 400 in
lemma log_three : lg 3 ≤ 317/200 := by
  have h := log_le_log (by positivity) (by exact_mod_cast (by decide : (3:ℕ)^200 ≤ 2^317) : (3:ℝ)^200 ≤ 2^317)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (div_le_iff₀ ln).mpr (by linarith only [h])

lemma bill_six : bill 6 = 36 := by
  have y := log_dyadic 1
  norm_num at y
  have h := log_prod (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<3)
  rw [y,show (2:ℝ)*3=6 by norm_num] at h
  norm_num [bill,rate,h]
  ring

lemma short_line {m : ℕ} (a : 6 ≤ m) (b : m ≤ 9) :
    bill m ≤ 8*(m:ℝ)-12 := by
  have l7 : lg 7 ≤ 17/6 := by
    have h := log_le_log (by positivity) (by norm_num : (7:ℝ)^6 ≤ 2^17)
    rw [log_pow,log_pow] at h
    push_cast at h
    exact (div_le_iff₀ ln).mpr (by linarith only [h])
  have l8 := log_dyadic 3
  norm_num at l8
  have l9 : lg 9 ≤ 16/5 := by
    rw [show (9:ℝ)=3*3 by norm_num,log_prod (by norm_num) (by norm_num)]
    linarith only [precise.2]
  rcases (show m=6 ∨ m=7 ∨ m=8 ∨ m=9 by omega) with rfl|rfl|rfl|rfl
  · rw [bill_six]; norm_num
  all_goals (norm_num [bill,rate]; linarith only [l7,l8,l9])

lemma short_score (cl : Joined P) (r : Reduces P) (u : P ⊆ X.powerset) (s : #X ≤ 7) :
    8*(#P:ℝ)-12 ≤ 2*AverageGap.mass P := by
  have d := discrete cl r X
  rw [inter_eq_left.mpr u] at d
  have c : 8*#P ≤ 2*(∑ Y ∈ P, #Y)+12 := by
    rcases le_or_gt #X 6 with h|h
    · exact (short_table d h).2.1
    have j := d.one
    rw [show #X=7 by omega] at j
    exact j
  rw [← CountAll.whole_weight,sub_le_iff_le_add]
  exact_mod_cast c

lemma initial_score (cl : Joined P) (r : Reduces P) (a : 5 ≤ #P) (b : #P ≤ 8) :
    bill #P ≤ 2*AverageGap.mass P := by
  rcases a.eq_or_lt with h|h
  · have c := five_cost cl r h.symm
    rw [← h]
    norm_num [bill,rate]
    linarith only [c,five_bounds.2]
  refine (short_line h (by omega)).trans ?_
  obtain ⟨X,x,u⟩ := top_row cl (by omega)
  rcases le_or_gt #X 7 with s|s
  · exact short_score cl r u s
  linarith only [top_cost r x,show 8 ≤ (#X:ℝ) by exact_mod_cast s,
    show (#P:ℝ) ≤ 8 by exact_mod_cast b]

lemma low_count (cl : Joined P) (r : Reduces P) (sub : P ⊆ X.powerset) (s : #X ≤ 5)
    (a : 9 ≤ #P) : bill #P ≤ 2*AverageGap.mass P := by
  have c := (discrete cl r X).count
  rw [inter_eq_left.mpr sub] at c
  have h : #P ≤ 9 := by
    rcases (show #X=0 ∨ #X=1 ∨ #X=2 ∨ #X=3 ∨ #X=4 ∨ #X=5 by omega)
      with u|u|u|u|u|u <;> rw [u] at c <;> exact c.trans (by decide)
  exact (short_line (by omega) h).trans (short_score cl r sub (by omega))

end Frankl.SharpMean
