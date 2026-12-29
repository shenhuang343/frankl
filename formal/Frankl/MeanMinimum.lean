module

public import Frankl.SixUnique

/-!
# The exact minimum at cutoff five and all families attaining it
-/

@[expose] public section
namespace Frankl.SharpMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma inserted (X : Finset α) (P : CubeFamily α) :
    (∑ Y ∈ insert X P, #Y) ≤ #X+∑ Y ∈ P, #Y := by
  by_cases h : X ∈ P
  · rw [insert_eq_of_mem h];omega
  rw [sum_insert h]

lemma weight_limit (f : Shape P) : ∑ X ∈ P, #X ≤ 18 := by
  obtain ⟨S,X,Y,n,s,x,y,t,rfl⟩ := f
  have z := card_union_add_card_inter X Y
  have h := card_sdiff_add_card_eq_card (show X ∩ Y ⊆ S from
    inter_subset_left.trans (subset_union_left.trans s))
  have a := inserted S {X ∪ Y,∅,X,Y,S \ (X ∩ Y)}
  have b := inserted (X ∪ Y) {∅,X,Y,S \ (X ∩ Y)}
  have c := inserted ∅ {X,Y,S \ (X ∩ Y)}
  have d := inserted X {Y,S \ (X ∩ Y)}
  have e := inserted Y {S \ (X ∩ Y)}
  rw [sum_singleton] at e
  rw [card_empty] at c
  omega

lemma tight_weight (cl : Joined P) (r : Reduces P) (m : #P = 6) :
    (∑ X ∈ P, #X) = 18 ↔ Shape P := by
  refine ⟨unique_six cl r m,fun f => le_antisymm (weight_limit f) ?_⟩
  have h := initial_score cl r (by omega) (by omega)
  rw [m,bill_six,← CountAll.whole_weight] at h
  have t : 36 ≤ 2*(∑ X ∈ P, #X) := by exact_mod_cast h
  omega

lemma log_six_eq : lg 6 = 1+lg 3 := by
  have y := log_dyadic 1
  norm_num at y
  have h := log_prod (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<3)
  rw [y,show (2:ℝ)*3=6 by norm_num] at h
  exact h

theorem minimum_gap (rule : FaceRule α) (cl : Joined P) (r : Reduces P) (m : 5 ≤ #P) :
    3-lg 6/2 ≤ ClassAverage.gap P := by
  have p : 0 < #P := by omega
  rw [ClassAverage.gap,le_sub_iff_add_le,le_div_iff₀ (by exact_mod_cast p : 0 < (#P:ℝ)),
    log_six_eq]
  linarith only [uniform_bill rule cl r m]

theorem minimum_iff (rule : FaceRule α) (cl : Joined P) (r : Reduces P) (m : 5 ≤ #P) :
    ClassAverage.gap P = 3-lg 6/2 ↔ #P = 6 ∧ Shape P := by
  by_cases e : #P = 6
  · rw [and_iff_right e,← tight_weight cl r e,ClassAverage.gap,e,← CountAll.whole_weight]
    push_cast
    constructor
    · intro h
      exact_mod_cast (show ((∑ X ∈ P, #X):ℝ) = 18 by linarith only [h])
    intro h
    rw [← Nat.cast_sum,h]
    push_cast
    ring
  have p : 0 < #P := by omega
  have h := full_bill rule cl r m
  rw [bill,rate,ite_eq_right e] at h
  have y : 3-lg 6/2 < ClassAverage.gap P := by
    rw [ClassAverage.gap,lt_sub_iff_add_lt,lt_div_iff₀ (by exact_mod_cast p : 0 < (#P:ℝ)),
      log_six_eq]
    have t := mul_le_mul_of_nonneg_right precise.1 (show 0 ≤ (#P:ℝ) by positivity)
    linarith only [h,t,show 0 < (#P:ℝ) by exact_mod_cast p]
  simp [e,ne_of_gt y]

def possible : Set ℝ :=
  {x | ∃ (n : ℕ) (P : CubeFamily (Fin n)), 5 ≤ #P ∧ Joined P ∧ Reduces P ∧
    ClassAverage.gap P = x}

theorem least (rules : ∀ n : ℕ, FaceRule (Fin n)) :
    IsLeast possible (3-lg 6/2) := by
  refine ⟨⟨5,FullRows.six,?_,FullRows.six_closed,FullRows.six_pass,FullRows.six_gap⟩,?_⟩
  · rw [FullRows.six_weight.1];decide
  rintro _ ⟨n,P,m,c,r,rfl⟩
  exact minimum_gap (rules n) c r m

end Frankl.SharpMean
