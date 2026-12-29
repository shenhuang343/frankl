module

public import Frankl.MeanTest
public import Frankl.SixInternal

/-!
# All equality cases for the six-row obstruction
-/

@[expose] public section
namespace Frankl.SharpMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma light_column {k : ℕ} (sub : P ⊆ S.powerset) (low : ∑ X ∈ P, #X < #S*k) :
    ∃ i ∈ S, degree P i < k := by
  by_contra! h
  have y : ∑ _i ∈ S, k ≤ ∑ i ∈ S, degree P i := sum_le_sum h
  rw [sum_const,smul_eq_mul,incidence sub] at y
  exact low.not_ge y

lemma wide_row (cl : Joined P) (r : Reduces P) (m : #P = 6)
    (w : ∑ X ∈ P, #X = 18) (top : S ∈ P) (sub : P ⊆ S.powerset) :
    #S = 5 ∧ ∃ U ∈ P, U ≠ S ∧ #U = 4 := by
  obtain ⟨Z,z,u⟩ := CountAll.top_size cl r (by omega)
  have a := card_le_card (mem_powerset.mp (sub z))
  obtain ⟨i,x,y⟩ := light_column (k:=4) sub (by omega)
  let A := {Y ∈ P | i ∉ Y}
  have c : Joined A := by
    intro Y p W q
    obtain ⟨v,t⟩ := mem_filter.mp p
    obtain ⟨e,b⟩ := mem_filter.mp q
    exact mem_filter.mpr ⟨cl _ v _ e,fun k => (mem_union.mp k).elim t b⟩
  have t : 3 ≤ #A := by
    have e : degree P i + #A = #P := card_filter_add_card_filter_not (s:=P) (fun Y => i ∈ Y)
    omega
  obtain ⟨Y,b,h⟩ := big_row c r (filter_subset ..) t
  have yx : Y ≠ S := fun e => (mem_filter.mp b).2 (e.symm ▸ x)
  have l := (mem_filter.mp b).1
  have f : Y ∈ P.erase S := mem_erase.mpr ⟨yx,l⟩
  have q := all_small_rows r ((erase_subset Y _).trans (erase_subset S P))
  have v : #((P.erase S).erase Y) = 4 := by
    have j := card_erase_add_one f
    have k := card_erase_add_one top
    omega
  rw [v,← CountAll.whole_weight] at q
  norm_num at q
  have j : 9 ≤ ∑ W ∈ (P.erase S).erase Y, #W := by exact_mod_cast q
  rw [← add_sum_erase _ _ top,← add_sum_erase _ _ f] at w
  exact ⟨by omega,Y,l,yx,by omega⟩

lemma remaining_rows (r : Reduces P) (m : #P = 6) (w : ∑ X ∈ P, #X = 18)
    (s : S ∈ P) (u : U ∈ P) (ns : #S = 5) (nu : #U = 4) :
    ∃ T : CubeFamily α, P = insert S (insert U (insert ∅ T)) ∧ #T = 3 ∧
      ∀ X ∈ T, #X = 3 := by
  have f : U ∈ P.erase S := mem_erase.mpr ⟨fun e => by rw [e] at nu;omega,u⟩
  let G := (P.erase S).erase U
  have a : #G = 4 := by
    unfold G
    rw [card_erase_of_mem f,card_erase_of_mem s,m]
  have t : ∑ X ∈ G, #X = 9 := by
    rw [← add_sum_erase _ _ s,← add_sum_erase _ _ f] at w
    unfold G
    omega
  have fit : G ⊆ P := (erase_subset U _).trans (erase_subset S P)
  let T := G.erase ∅
  have b : ∀ X ∈ T, 3 ≤ #X := fun X x =>
    ConeGap.three r (fit (mem_of_mem_erase x)) (ne_empty_iff_nonempty.mp (ne_of_mem_erase x))
  have l : ∑ _X ∈ T, 3 ≤ ∑ X ∈ T, #X := sum_le_sum b
  have h := l.trans (sum_le_sum_of_subset (erase_subset ∅ G))
  rw [sum_const,smul_eq_mul,t] at h
  have z : ∅ ∈ G := by
    by_contra k
    unfold T at h
    rw [erase_eq_of_notMem k,a] at h
    omega
  have size : #T = 3 := by unfold T;rw [card_erase_of_mem z,a]
  refine ⟨T,?_,size,?_⟩
  · unfold T
    rw [insert_erase z]
    unfold G
    rw [insert_erase f,insert_erase s]
  intro X x
  by_contra! j
  have lt : ∑ _X ∈ T, 3 < ∑ Y ∈ T, #Y :=
    sum_lt_sum b ⟨X,x,lt_of_le_of_ne (b X x) (Ne.symm j)⟩
  have g := lt.trans_le (sum_le_sum_of_subset (erase_subset ∅ G))
  rw [sum_const,smul_eq_mul,size,t] at g
  omega


lemma pick_two (sub : H ⊆ S.powerset) (s : #S = 5)
    (m : #H = 3) (rows : ∀ X ∈ H, #X = 3) :
    ∃ X ∈ H, ∃ Y ∈ H, X ≠ Y ∧ #(X ∪ Y) = 4 := by
  have t : ∑ X ∈ H, #X = ∑ _X ∈ H, 3 := sum_congr rfl rows
  rw [sum_const,smul_eq_mul,m] at t
  obtain ⟨i,x,d⟩ := light_column (k:=2) sub (by omega)
  have l : 1 < #{Y ∈ H | i ∉ Y} := by
    have e : degree H i + #{Y ∈ H | i ∉ Y} = #H :=
      card_filter_add_card_filter_not (s:=H) (fun Y => i ∈ Y)
    omega
  obtain ⟨X,u,Y,v,w⟩ := one_lt_card.mp l
  obtain ⟨a,b⟩ := mem_filter.mp u
  obtain ⟨c,f⟩ := mem_filter.mp v
  have p := rows X a
  have q := rows Y c
  have h : X ∪ Y ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨union_subset (mem_powerset.mp (sub a)) (mem_powerset.mp (sub c)),
      fun k => (mem_union.mp (k.symm ▸ x)).elim b f⟩
  have t := card_lt_card h
  refine ⟨X,a,Y,c,w,?_⟩
  by_contra! g
  have e := eq_of_subset_of_card_le (subset_union_left (s₁:=X) (s₂:=Y)) (by omega)
  have j := eq_of_subset_of_card_le (subset_union_right (s₁:=X) (s₂:=Y)) (by omega)
  exact w (e.trans j.symm)

lemma deletion (m : #H = 3) (x : X ∈ H) (y : Y ∈ H) (xy : X ≠ Y) :
    ∃ Z ∈ H, H = {X,Y,Z} := by
  have a : Y ∈ H.erase X := mem_erase.mpr ⟨xy.symm,y⟩
  obtain ⟨Z,z⟩ := card_eq_one.mp (show #((H.erase X).erase Y) = 1 by
    rw [card_erase_of_mem a,card_erase_of_mem x,m])
  refine ⟨Z,mem_of_mem_erase (mem_of_mem_erase (show Z ∈ (H.erase X).erase Y by simp [z])),?_⟩
  rw [← z,insert_erase a,insert_erase x]

end Frankl.SharpMean
