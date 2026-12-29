module

public import Frankl.FourthFaces

/-!
# The quarter threshold for arbitrary prescriptions
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


abbrev Above (V : Finset α) (P : CubeFamily α) := 2^#V < 4*#(P ∩ V.powerset)

/-- An inclusion-minimal ground above the threshold. -/
lemma minimal (n : 2 ≤ #V) (d : Above V P) :
    ∃ W ⊆ V, 2 ≤ #W ∧ (TripleFC.Rich W P ∨ Dense W (P ∩ W.powerset)) := by
  let B := V.powerset.filter fun W => 2 ≤ #W ∧ Above W P
  have v : V ∈ B := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n,d⟩
  obtain ⟨W,w,e⟩ := exists_min_image B card ⟨V,v⟩
  obtain ⟨s,m,y⟩ := mem_filter.mp w
  have t := mem_powerset.mp s
  refine ⟨W,t,m,?_⟩
  by_cases b : #W ≤ 6
  · left
    unfold Above at y
    unfold TripleFC.Rich
    rcases (show #W=2 ∨ #W=3 ∨ #W=4 ∨ #W=5 ∨ #W=6 by omega) with u|u|u|u|u <;>
      rw [u] at y ⊢ <;> omega
  right
  refine ⟨inter_subset_right,by omega,y.le,?_⟩
  intro U a r l
  rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr a)]
  by_contra! z
  exact l.not_ge (e U (mem_filter.mpr ⟨mem_powerset.mpr (a.trans t),r,z⟩))

theorem quarter (n : 2 ≤ #V) (d : 2^#V < 4*#(P ∩ V.powerset)) : FC V P := by
  obtain ⟨W,t,m,u|v⟩ := minimal n d
  · exact subfamily (density39 m u) t Subset.rfl
  exact subfamily (complete v) t inter_subset_left

/-- With at least seven marks the endpoint itself is sufficient. -/
theorem seven (n : 7 ≤ #V) (d : 2^#V ≤ 4*#(P ∩ V.powerset)) : FC V P := by
  by_contra f
  apply f
  refine subfamily (Q:=P ∩ V.powerset) (complete ⟨inter_subset_right,n,d,?_⟩)
    Subset.rfl inter_subset_left
  intro W w m _
  rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr w)]
  exact le_of_not_gt fun v => f (subfamily (quarter m v) w Subset.rfl)

theorem every_ground (f : ¬ FC V P) (w : W ⊆ V) (n : 2 ≤ #W) :
    4*#(P ∩ W.powerset) ≤ 2^#W :=
  le_of_not_gt fun v => f (subfamily (quarter n v) w Subset.rfl)

theorem every_large (f : ¬ FC V P) (w : W ⊆ V) (n : 7 ≤ #W) :
    4*#(P ∩ W.powerset) < 2^#W :=
  lt_of_not_ge fun v => f (subfamily (seven n v) w Subset.rfl)



lemma augmented_fc (f : FC V (unions P)) (c : Joined H) (s : P ⊆ H) :
    ∃ i ∈ V, #(insert ∅ H) ≤ 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,x,t⟩ := f _ (empty_joined c) (generated c s)
  exact ⟨i,x,by rwa [same_count] at t⟩

lemma from_unions (f : FC V (unions P)) : FC V P := by
  intro H c s
  obtain ⟨i,x,t⟩ := augmented_fc f c s
  exact ⟨i,x,(card_le_card (subset_insert ..)).trans t⟩

theorem union_quarter (n : 2 ≤ #V) (d : 2^#V < 4*#(unions P ∩ V.powerset)) : FC V P :=
  from_unions (quarter n d)

theorem union_seven (n : 7 ≤ #V) (d : 2^#V ≤ 4*#(unions P ∩ V.powerset)) : FC V P :=
  from_unions (seven n d)

theorem sparse_unions (f : ¬ FC V P) (w : W ⊆ V) (n : 2 ≤ #W) :
    4*#(unions P ∩ W.powerset) ≤ 2^#W :=
  every_ground (fun z => f (from_unions z)) w n

theorem sparse_large (f : ¬ FC V P) (w : W ⊆ V) (n : 7 ≤ #W) :
    4*#(unions P ∩ W.powerset) < 2^#W :=
  every_large (fun z => f (from_unions z)) w n

theorem strict_when_missing (n : 2 ≤ #V) (d : 2^#V < 4*#(unions P ∩ V.powerset))
    (c : Joined H) (s : P ⊆ H) (e : ∅ ∉ H) : ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,x,t⟩ := augmented_fc (quarter n d) c s
  rw [card_insert_of_notMem e] at t
  exact ⟨i,x,t⟩

theorem strict_large (n : 7 ≤ #V) (d : 2^#V ≤ 4*#(unions P ∩ V.powerset))
    (c : Joined H) (s : P ⊆ H) (e : ∅ ∉ H) : ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,x,t⟩ := augmented_fc (seven n d) c s
  rw [card_insert_of_notMem e] at t
  exact ⟨i,x,t⟩


end Frankl.QuarterFC
