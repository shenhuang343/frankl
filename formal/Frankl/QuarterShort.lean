module

public import Frankl.QuarterMiddle

/-!
# The small counts for internal families and strict failures
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma avoids_wide (cl : Joined P) (r : Reduces P) (i : α) (d : degree P i+3 ≤ #P) :
    ∃ X ∈ P, i ∉ X ∧ 4 ≤ #X := by
  let A := {Y ∈ P | i ∉ Y}
  have c : Joined A := by
    intro Y p W q
    obtain ⟨v,t⟩ := mem_filter.mp p
    obtain ⟨e,b⟩ := mem_filter.mp q
    exact mem_filter.mpr ⟨cl _ v _ e,fun k => (mem_union.mp k).elim t b⟩
  have s : 3 ≤ #A := by
    have e : degree P i+#A = #P := card_filter_add_card_filter_not (s:=P) (fun Y => i ∈ Y)
    omega
  obtain ⟨X,x,h⟩ := big_row c r (filter_subset ..) s
  exact ⟨X,(mem_filter.mp x).1,(mem_filter.mp x).2,h⟩

lemma two_rows (r : Reduces P) (v : S ∈ P) (w : X ∈ P.erase S) (b : 4 ≤ #X) :
    #S+3*#P ≤ (∑ Y ∈ P, #Y)+5 := by
  have z := all_small_rows r ((erase_subset X _).trans (erase_subset S P))
  rw [← CountAll.whole_weight,sub_le_iff_le_add] at z
  have u : 3*#((P.erase S).erase X) ≤ (∑ Y ∈ (P.erase S).erase X, #Y)+3 := by
    exact_mod_cast z
  rw [← add_sum_erase _ _ v,← add_sum_erase _ _ w]
  have := card_erase_add_one v
  have := card_erase_add_one w
  omega

theorem short_cost (cl : Joined P) (r : Reduces P) (m : #P ≤ 9) :
    8*(#P:ℝ)-12 ≤ 2*AverageGap.mass P := by
  by_cases k : #P=0
  · rw [k,← CountAll.whole_weight]
    rw [card_eq_zero.mp k]
    norm_num
  obtain ⟨S,v,t⟩ := top_row cl (by omega)
  rcases le_or_gt #S 7 with s|s
  · exact short_score cl r t s
  have u := top_cost r v
  rw [← CountAll.whole_weight] at u ⊢
  have z : #S+3*#P ≤ (∑ Y ∈ P, #Y)+6 := by
    exact_mod_cast (show (#S:ℝ)+3*#P ≤ (∑ Y ∈ P, #Y:ℕ)+6 by linarith only [u])
  rw [sub_le_iff_le_add]
  suffices 8*#P ≤ 2*(∑ Y ∈ P, #Y)+12 by exact_mod_cast this
  by_contra! l
  obtain ⟨i,a,d⟩ := light_column (k:=7) t (by omega)
  obtain ⟨X,x,b,g⟩ := avoids_wide cl r i (by omega)
  have p := two_rows (X:=X) r v (mem_erase.mpr ⟨fun e => b (e.symm ▸ a),x⟩) g
  omega

lemma three_rows (r : Reduces P) (v : S ∈ P) (w : X ∈ P.erase S) (b : 4 ≤ #X)
    (z : Y ∈ (P.erase S).erase X) (c : 4 ≤ #Y) :
    #S+3*#P ≤ (∑ Z ∈ P, #Z)+4 := by
  have t := all_small_rows r ((erase_subset Y _).trans
    ((erase_subset X _).trans (erase_subset S P)))
  rw [← CountAll.whole_weight,sub_le_iff_le_add] at t
  have u : 3*#(((P.erase S).erase X).erase Y) ≤
      (∑ Z ∈ ((P.erase S).erase X).erase Y, #Z)+3 := by exact_mod_cast t
  rw [← add_sum_erase _ _ v,← add_sum_erase _ _ w,← add_sum_erase _ _ z]
  have := card_erase_add_one v
  have := card_erase_add_one w
  have := card_erase_add_one z
  omega


theorem strict_cost (cl : Joined P) (r : Strict P) (m : 5 ≤ #P)
    (v : S ∈ P) (s : P ⊆ S.powerset) :
    #S+3*#P ≤ (∑ Z ∈ P, #Z)+4 := by
  have red : Reduces P := fun _ => fails_stop cl r
  obtain ⟨U,u,h⟩ := big_row cl red (Subset.refl P) (by omega)
  obtain ⟨i,a⟩ := card_pos.mp (show 0 < #U by omega)
  have b (j : α) := avoids_wide cl red j (by have := r j; omega)
  obtain ⟨X,x,d,g⟩ := b i
  obtain ⟨j,t⟩ := card_pos.mp (show 0 < #X by omega)
  obtain ⟨Y,y,e,k⟩ := b j
  have p : X ∈ P.erase S := mem_erase.mpr ⟨fun r =>
    d (r.symm ▸ mem_powerset.mp (s u) a),x⟩
  have q : Y ∈ (P.erase S).erase X := mem_erase.mpr ⟨fun r =>
    e (r.symm ▸ t),mem_erase.mpr ⟨fun r => e (r.symm ▸ mem_powerset.mp (s x) t),y⟩⟩
  exact three_rows red v p g q k

lemma total_cap {k : ℕ} (r : Strict P) (s : P ⊆ S.powerset) (m : #P ≤ 2*k+2) :
    (∑ Z ∈ P, #Z) ≤ #S*k := by
  have u : ∑ i ∈ S, degree P i ≤ ∑ _i ∈ S, k :=
    sum_le_sum fun i _ => by have := r i; omega
  rwa [sum_const,smul_eq_mul,incidence s] at u

theorem short_strict (cl : Joined P) (r : Strict P) (m : 5 ≤ #P) (k : #P ≤ 9) :
    (#P:ℝ)*lg #P+7/2*#P < 2*AverageGap.mass P := by
  obtain ⟨S,v,s⟩ := top_row cl (by omega)
  have t := strict_cost cl r m v s
  have a := total_cap (k:=3) r s
  have b := total_cap (k:=4) r s (by omega)
  rw [← CountAll.whole_weight]
  rcases (show #P=5 ∨ #P=6 ∨ #P=7 ∨ #P=8 ∨ #P=9 by omega) with e|e|e|e|e <;>
    rw [e]
  · exact from_table (k:=16) (by decide) (by decide) (by omega)
  · exact from_table (k:=21) (by decide) (by decide) (by omega)
  · exact from_table (k:=26) (by decide) (by decide) (by omega)
  · exact from_table (k:=30) (by decide) (by decide) (by omega)
  exact from_table (k:=31) (by decide) (by decide) (by omega)

lemma counts (cl : Joined P) (r : Reduces P) (V : Finset α)
    (m : 10 ≤ #(P ∩ V.powerset)) : 6 ≤ #V := by
  have d := (discrete cl r V).count
  by_contra! z
  rcases (show #V=0 ∨ #V=1 ∨ #V=2 ∨ #V=3 ∨ #V=4 ∨ #V=5 by omega)
    with q|q|q|q|q|q <;> rw [q] at d <;> norm_num [LevelGap.bounds,nextBounds] at d <;> omega

end Frankl.QuarterMean
