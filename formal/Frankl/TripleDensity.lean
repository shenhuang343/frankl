module

public import Frankl.TripleFees

/-!
# Internal density 39/148 suffices for Frankl-completeness
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

/-- Sufficient for a certificate even if the rows do not form a union-closed family. -/
lemma min_census (p : P ⊆ V.powerset) (d : 39*2^#V ≤ 148*#P)
    (one : ∀ i ∈ V, 148*#(P ∩ (V.erase i).powerset) ≤ 39*2^#(V.erase i))
    (two : ∀ i ∈ V, ∀ j ∈ V.erase i,
      148*#(P ∩ ((V.erase i).erase j).powerset) ≤ 39*2^#((V.erase i).erase j))
    (three : ∀ i ∈ V, ∀ j ∈ V.erase i, ∀ k ∈ (V.erase i).erase j,
      148*#(P ∩ (((V.erase i).erase j).erase k).powerset) ≤
        39*2^#(((V.erase i).erase j).erase k)) :
    Census V P := by
  have e (i : α) (hi : i ∈ V) : 2^#V = 2^#(V.erase i)*2 := by
    rw [← pow_succ,card_erase_add_one hi]
  constructor
  · intro i hi
    have b := one i hi
    have f := col_size p i
    rw [e i hi] at d
    rw [size_erase hi]
    exact_mod_cast (show 39*2^#(V.erase i) ≤ 148*#(col P i) by omega)
  · intro i hi j hj
    have b := two i hi j hj
    have w : (2:ℕ)^#(V.erase i) = 2^#((V.erase i).erase j)*2 := by
      rw [← pow_succ,card_erase_add_one hj]
    rw [e i hi,w] at d
    rw [size_erase hi]
    exact_mod_cast (show 117*2^#(V.erase i) + 296*#(P ∩ ((V.erase i).erase j).powerset) ≤
      296*#P by omega)
  intro i hi j hj k hk
  have b := three i hi j hj k hk
  have w : (2:ℕ)^#(V.erase i) = 2^#((V.erase i).erase j)*2 := by
    rw [← pow_succ,card_erase_add_one hj]
  have v : (2:ℕ)^#((V.erase i).erase j) = 2^#(((V.erase i).erase j).erase k)*2 := by
    rw [← pow_succ,card_erase_add_one hk]
  rw [e i hi,w,v] at d
  rw [size_erase hi]
  exact_mod_cast (show 273*2^#(V.erase i) + 592*#(P ∩ (((V.erase i).erase j).erase k).powerset)
    ≤ 592*#P by omega)

abbrev Rich (V : Finset α) (P : CubeFamily α) :=
  39*2^#V ≤ 148*#(P ∩ V.powerset)

/-- Find a smaller ground carrying the old density certificate or all three counts. -/
theorem witness (n : 2 ≤ #V) (h : Rich V P) :
    ∃ W ⊆ V, 2 ≤ #W ∧ (DeepFC.Rich W P ∨ Census W (P ∩ W.powerset)) := by
  let D := V.powerset.filter fun W => 2 ≤ #W ∧ Rich W P
  have v : V ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n,h⟩
  obtain ⟨W,w,e⟩ := exists_min_image D card ⟨V,v⟩
  obtain ⟨s,m,d⟩ := mem_filter.mp w
  have t := mem_powerset.mp s
  refine ⟨W,t,m,?_⟩
  by_cases b : #W ≤ 4
  · left
    unfold Rich at d
    unfold DeepFC.Rich
    rcases (show #W = 2 ∨ #W = 3 ∨ #W = 4 by omega) with u|u|u <;> rw [u] at d ⊢ <;> omega
  right
  have l (X) (x : X ⊆ W) (r : 2 ≤ #X) (z : #X < #W) :
      148*#(P ∩ W.powerset ∩ X.powerset) ≤ 39*2^#X := by
    rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr x)]
    by_contra! g
    exact z.not_ge (e X (mem_filter.mpr ⟨mem_powerset.mpr (x.trans t),r,g.le⟩))
  refine min_census inter_subset_right d ?_ ?_ ?_
  · intro i hi
    have := card_erase_add_one hi
    exact l _ (erase_subset ..) (by omega) (by omega)
  · intro i hi j hj
    have := card_erase_add_one hi
    have := card_erase_add_one hj
    exact l _ ((erase_subset ..).trans (erase_subset ..)) (by omega) (by omega)
  intro i hi j hj k hk
  have := card_erase_add_one hi
  have := card_erase_add_one hj
  have := card_erase_add_one hk
  exact l _ ((erase_subset ..).trans ((erase_subset ..).trans (erase_subset ..)))
    (by omega) (by omega)

/-- Internal density at least 39/148 on two or more marked columns suffices. -/
theorem density39 (n : 2 ≤ #V) (h : 39*2^#V ≤ 148*#(P ∩ V.powerset)) :
    FC V P := by
  obtain ⟨W,t,m,d|k⟩ := witness n h
  · exact subfamily (DeepFC.density m d) t Subset.rfl
  exact subfamily (complete39 inter_subset_right k m) t inter_subset_left

theorem whole39 (p : P ⊆ V.powerset) (n : 2 ≤ #V) (h : 39*2^#V ≤ 148*#P) :
    FC V P := density39 n (by rwa [inter_eq_left.mpr p])

theorem sparse39 (f : ¬ FC V P) (n : 2 ≤ #V) :
    148*#(P ∩ V.powerset) < 39*2^#V := lt_of_not_ge (fun h => f (density39 n h))

theorem augmented39 (n : 2 ≤ #V) (d : 39*2^#V ≤ 148*#(unions P ∩ V.powerset))
    (c : Joined H) (s : P ⊆ H) :
    ∃ i ∈ V, #(insert ∅ H) ≤ 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,x,t⟩ := density39 n d _ (empty_joined c) (generated c s)
  exact ⟨i,x,by rwa [same_count] at t⟩

theorem union_density39 (n : 2 ≤ #V) (d : 39*2^#V ≤ 148*#(unions P ∩ V.powerset)) :
    FC V P := by
  intro H c s
  obtain ⟨i,x,t⟩ := augmented39 n d c s
  exact ⟨i,x,(card_le_card (subset_insert ..)).trans t⟩

theorem strict39 (n : 2 ≤ #V) (d : 39*2^#V ≤ 148*#(unions P ∩ V.powerset))
    (c : Joined H) (s : P ⊆ H) (e : ∅ ∉ H) : ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,x,t⟩ := augmented39 n d c s
  rw [card_insert_of_notMem e] at t
  exact ⟨i,x,t⟩

theorem every_ground39 (f : ¬ FC V P) (w : W ⊆ V) (n : 2 ≤ #W) :
    148*#(unions P ∩ W.powerset) < 39*2^#W :=
  lt_of_not_ge (fun h => f (subfamily (union_density39 n h) w Subset.rfl))

end Frankl.TripleFC
