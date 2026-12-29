module

public import Frankl.SectionFaces
public import Frankl.UnionDensity

/-!
# Frankl-completeness at internal density eleven fortieths
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

/-- Sufficient for a certificate even if the rows do not form a union-closed family. -/
lemma min_hits (p : P ⊆ V.powerset) (d : 11*2^#V ≤ 40*#P)
    (one : ∀ i ∈ V, 40*#(P ∩ (V.erase i).powerset) ≤ 11*2^#(V.erase i))
    (two : ∀ i ∈ V, ∀ j ∈ V.erase i,
      40*#(P ∩ ((V.erase i).erase j).powerset) ≤ 11*2^#((V.erase i).erase j)) :
    Hits V P := by
  have e (i : α) (hi : i ∈ V) : 2^#V = 2^#(V.erase i)*2 := by
    rw [← pow_succ,card_erase_add_one hi]
  constructor
  · intro i hi
    have b := one i hi
    have f := col_size p i
    rw [e i hi] at d
    rw [size_erase hi]
    exact_mod_cast (show 11*2^#(V.erase i) ≤ 40*#(col P i) by omega)
  intro i hi j hj
  have b := two i hi j hj
  have w : (2:ℕ)^#(V.erase i) = 2^#((V.erase i).erase j)*2 := by
    rw [← pow_succ,card_erase_add_one hj]
  rw [e i hi,w] at d
  rw [size_erase hi]
  exact_mod_cast (show 33*2^#(V.erase i) + 80*#(P ∩ ((V.erase i).erase j).powerset) ≤
    80*#P by omega)


/-- A subset of two or more columns with internal density at least 11/40
forces an abundant column in every finite union-closed extension. -/
theorem density (n : 2 ≤ #V) (h : 11*2^#V ≤ 40*#(P ∩ V.powerset)) :
    FC V P := by
  let D := V.powerset.filter fun W => 2 ≤ #W ∧ 11*2^#W ≤ 40*#(P ∩ W.powerset)
  have v : V ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n,h⟩
  obtain ⟨W,w,e⟩ := exists_min_image D card ⟨V,v⟩
  obtain ⟨s,m,d⟩ := mem_filter.mp w
  have t := mem_powerset.mp s
  refine subfamily (W:=W) (Q:=P ∩ W.powerset) ?_ t inter_subset_left
  by_cases b : #W ≤ 3
  · refine tiny inter_subset_right m b ?_
    rcases (show #W = 2 ∨ #W = 3 by omega) with u|u <;> rw [u] at d ⊢ <;> omega
  have l (X) (x : X ⊆ W) (r : 2 ≤ #X) (z : #X < #W) :
      40*#(P ∩ W.powerset ∩ X.powerset) ≤ 11*2^#X := by
    rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr x)]
    by_contra! g
    exact z.not_ge (e X (mem_filter.mpr ⟨mem_powerset.mpr (x.trans t),r,g.le⟩))
  refine complete inter_subset_right (min_hits inter_subset_right d ?_ ?_) m
  · intro i hi
    have := card_erase_add_one hi
    exact l _ (erase_subset ..) (by omega) (by omega)
  intro i hi j hj
  have := card_erase_add_one hi
  have := card_erase_add_one hj
  exact l _ ((erase_subset ..).trans (erase_subset ..)) (by omega) (by omega)

theorem whole (p : P ⊆ V.powerset) (n : 2 ≤ #V) (h : 11*2^#V ≤ 40*#P) :
    FC V P := density n (by rwa [inter_eq_left.mpr p])

theorem sparse (f : ¬ FC V P) (n : 2 ≤ #V) :
    40*#(P ∩ V.powerset) < 11*2^#V := lt_of_not_ge (fun h => f (density n h))

theorem augmented (n : 2 ≤ #V) (d : 11*2^#V ≤ 40*#(unions P ∩ V.powerset))
    (c : Joined H) (s : P ⊆ H) :
    ∃ i ∈ V, #(insert ∅ H) ≤ 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,x,t⟩ := density n d _ (empty_joined c) (generated c s)
  exact ⟨i,x,by rwa [same_count] at t⟩

theorem union_density (n : 2 ≤ #V) (d : 11*2^#V ≤ 40*#(unions P ∩ V.powerset)) :
    FC V P := by
  intro H c s
  obtain ⟨i,x,t⟩ := augmented n d c s
  exact ⟨i,x,(card_le_card (subset_insert ..)).trans t⟩

theorem strict (n : 2 ≤ #V) (d : 11*2^#V ≤ 40*#(unions P ∩ V.powerset))
    (c : Joined H) (s : P ⊆ H) (e : ∅ ∉ H) : ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,x,t⟩ := augmented n d c s
  rw [card_insert_of_notMem e] at t
  exact ⟨i,x,t⟩

theorem every_ground (f : ¬ FC V P) (w : W ⊆ V) (n : 2 ≤ #W) :
    40*#(unions P ∩ W.powerset) < 11*2^#W :=
  lt_of_not_ge (fun h => f (subfamily (union_density n h) w Subset.rfl))

end Frankl.DeepFC
