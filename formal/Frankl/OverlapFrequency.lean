module

public import Frankl.OverlapReduction

/-!
# A finite-size correction to the four-column frequency ratio
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

def CountBill (e : Fin 4 ↪ α) (H : CubeFamily α) :=
  31 * (#(H.filter (e 0 ∈ ·)) + #(H.filter (e 1 ∈ ·))) +
  24 * (#(H.filter (e 2 ∈ ·)) + #(H.filter (e 3 ∈ ·)))

theorem missing_bill (c : Joined H) (s : Triples e H) (u : Deficit e H 0) (x : ∅ ∉ H) :
    54 * #H + 136 ≤ CountBill e H := by
  have d := empty_joined c
  have r := s.augment.core_in d (mem_insert_self ..)
  have v := u.augment x
  have w := weighted_counts d (internal d r v (by decide)) v
  simp only [card_insert_of_notMem x,same_count] at w
  unfold CountBill
  omega

theorem frequency_bill (c : Joined H) (s : Triples e H) (u : Deficit e H 1) :
    54 * #H + 82 ≤ CountBill e H := by
  by_cases x : ∅ ∈ H
  · exact weighted_counts c (internal c (s.core_in c x) u (by decide)) u
  have v : Deficit e H 0 := fun t => (u t).trans (by decide)
  have w := missing_bill c s v x
  omega

lemma peak (v : 54 * #H + 2*k ≤ CountBill e H) :
    ∃ t, 27 * #H + k ≤ 55 * #(H.filter (e t ∈ ·)) := by
  by_contra! h
  have a := h 0
  have b := h 1
  have d := h 2
  have f := h 3
  unfold CountBill at v
  omega

theorem frequency (c : Joined H) (s : Triples e H) :
    ∃ t, #H ≤ 2*#(H.filter (e t ∈ ·)) ∨
      27 * #H + 41 ≤ 55 * #(H.filter (e t ∈ ·)) := by
  by_cases h : ∃ t, #H ≤ 2*#(H.filter (e t ∈ ·))
  · obtain ⟨t,v⟩ := h
    exact ⟨t,.inl v⟩
  push Not at h
  obtain ⟨t,v⟩ := peak (k:=41) (frequency_bill c s (one_deficit h))
  exact ⟨t,.inr v⟩

theorem missing_frequency (c : Joined H) (s : Triples e H) (x : ∅ ∉ H) :
    ∃ t, #H < 2*#(H.filter (e t ∈ ·)) ∨
      27 * #H + 68 ≤ 55 * #(H.filter (e t ∈ ·)) := by
  by_cases h : ∃ t, #H < 2*#(H.filter (e t ∈ ·))
  · obtain ⟨t,v⟩ := h
    exact ⟨t,.inl v⟩
  push Not at h
  have u : Deficit e H 0 := by
    intro t
    have y := h t
    unfold bias
    omega
  obtain ⟨t,v⟩ := peak (k:=68) (missing_bill c s u x)
  exact ⟨t,.inr v⟩

theorem limiting (c : Joined H) (s : Triples e H) :
    ∃ t, 27 * #H < 55 * #(H.filter (e t ∈ ·)) := by
  have n : 0 < #H := card_pos.mpr ⟨_,s.1⟩
  obtain ⟨t,v⟩ := frequency c s
  exact ⟨t,by omega⟩


end Frankl.TwoTriples
