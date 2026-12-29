module

public import Frankl.SextetConsequence

/-!
# The inclusive quarter threshold from five marks onward
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- At and above one quarter, any prescription on at least five marks is
Frankl-complete. The evidence for the two small cases is analytic. -/
theorem inclusive (n : 5 ≤ #V) (d : 2^#V ≤ 4*#(P ∩ V.powerset)) : FC V P := by
  rcases (show #V=5 ∨ #V=6 ∨ 7≤#V by omega) with b|b|b
  · exact five b d
  · exact six b d
  exact seven b d

theorem inclusive_unions (n : 5 ≤ #V) (d : 2^#V ≤ 4*#(unions P ∩ V.powerset)) :
    FC V P := from_unions (inclusive n d)

theorem strict_sparsity (f : ¬ FC V P) (w : W ⊆ V) (n : 5 ≤ #W) :
    4*#(unions P ∩ W.powerset) < 2^#W :=
  lt_of_not_ge fun s => f (subfamily (inclusive_unions n s) w Subset.rfl)

theorem strict_without_empty (n : 5 ≤ #V) (d : 2^#V ≤ 4*#(unions P ∩ V.powerset))
    (c : Joined H) (s : P ⊆ H) (e : ∅ ∉ H) :
    ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,hi,t⟩ := augmented_fc (inclusive n d) c s
  rw [card_insert_of_notMem e] at t
  exact ⟨i,hi,t⟩

lemma incompatible (n : 5 ≤ #V) (d : 2^#V ≤ 4*#(H ∩ V.powerset))
    (c : Joined H) (r : AtMostHalf V H) (z : NoSmall V H) : False := by
  rcases (show #V=5 ∨ #V=6 ∨ 7≤#V by omega) with b|b|b
  · exact clean_five b d c r z
  · exact clean_six b d c r z
  exact no_clean_large b d c r z

theorem strict_clean (n : 5 ≤ #V) (d : 2^#V ≤ 4*#(H ∩ V.powerset))
    (c : Joined H) (z : NoSmall V H) :
    ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  by_contra! b
  exact incompatible n d c b z

lemma four_left (d : Enough V H) (c : Joined H) (r : AtMostHalf V H)
    (z : NoSingle V H) : #V ≤ 4 := by
  by_contra! n
  exact incompatible n d c r (five_clean d c r z n)

theorem free_structure (n : 2 ≤ #V) (d : 2^#V ≤ 4*#(H ∩ V.powerset))
    (c : Joined H) (r : AtMostHalf V H) :
    ∅ ∈ H ∧ #(rest V H) ≤ 4 ∧
    (∀ X ∈ H, ∀ Y ⊆ free V H, (X \ free V H) ∪ Y ∈ H) :=
  ⟨enough_empty n d c r,
    four_left (enough_drop d (free_sub V H) (free_delete c r)) c
      (r.mono sdiff_subset) (no_single V H),
    fun _ x _ y => free_product c r x y⟩

end Frankl.EndpointFC
