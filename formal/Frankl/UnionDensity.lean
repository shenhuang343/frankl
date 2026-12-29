module

public import Frankl.SeventeenSixtieths

/-!
# Density of the family of all unions, including the empty union
-/

@[expose] public section
namespace Frankl.FinerFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def unions (P : CubeFamily α) := P.powerset.image (fun R => R.biUnion id)

lemma includes (P : CubeFamily α) : insert ∅ P ⊆ unions P := by
  intro X x
  rcases mem_insert.mp x with h|h
  · exact mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),by simp [h]⟩
  exact mem_image.mpr ⟨{X},mem_powerset.mpr (singleton_subset_iff.mpr h),by simp⟩

lemma empty_joined (c : Joined H) : Joined (insert ∅ H) := by
  intro X x Y y
  rcases mem_insert.mp x with rfl|p
  · simpa only [empty_union] using y
  rcases mem_insert.mp y with rfl|q
  · simpa only [union_empty] using x
  exact mem_insert_of_mem (c _ p _ q)

lemma generated (c : Joined H) (s : P ⊆ H) : unions P ⊆ insert ∅ H := by
  intro X x
  obtain ⟨R,r,rfl⟩ := mem_image.mp x
  have u := (mem_powerset.mp r).trans s
  clear x r
  induction R using Finset.induction_on with
  | empty => simp
  | @insert Y R h ih =>
    rw [biUnion_insert]
    exact empty_joined c _ (mem_insert_of_mem (u (mem_insert_self ..))) _
      (ih ((subset_insert ..).trans u))

lemma same_count (H : CubeFamily α) (i : α) :
    #((insert ∅ H).filter (i ∈ ·)) = #(H.filter (i ∈ ·)) := by
  rw [filter_insert]
  simp

theorem augmented (n : 2 ≤ #V) (d : 17*2^#V ≤ 60*#(unions P ∩ V.powerset))
    (c : Joined H) (s : P ⊆ H) :
    ∃ i ∈ V, #(insert ∅ H) ≤ 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,x,t⟩ := density n d _ (empty_joined c) (generated c s)
  exact ⟨i,x,by rwa [same_count] at t⟩

theorem union_density (n : 2 ≤ #V) (d : 17*2^#V ≤ 60*#(unions P ∩ V.powerset)) :
    FC V P := by
  intro H c s
  obtain ⟨i,x,t⟩ := augmented n d c s
  exact ⟨i,x,(card_le_card (subset_insert ..)).trans t⟩

theorem strict (n : 2 ≤ #V) (d : 17*2^#V ≤ 60*#(unions P ∩ V.powerset))
    (c : Joined H) (s : P ⊆ H) (e : ∅ ∉ H) : ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,x,t⟩ := augmented n d c s
  rw [card_insert_of_notMem e] at t
  exact ⟨i,x,t⟩

theorem every_ground (f : ¬ FC V P) (w : W ⊆ V) (n : 2 ≤ #W) :
    60*#(unions P ∩ W.powerset) < 17*2^#W :=
  lt_of_not_ge (fun h => f (subfamily (union_density n h) w Subset.rfl))

end Frankl.FinerFC
