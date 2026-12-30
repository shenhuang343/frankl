module

public import Frankl.NearPayment

/-!
# The sharp bounds on the smallest possible ground set
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}

lemma OnlyTwo.triples (u : OnlyTwo e H) : Triples e H := by
  have v : H.filter (fun X => #X = 3) ⊆ H := filter_subset ..
  rw [u] at v
  exact ⟨v (by simp),v (by simp)⟩

lemma OnlyTwo.augment (u : OnlyTwo e H) : OnlyTwo e (insert ∅ H) := by
  unfold OnlyTwo at u ⊢
  rw [filter_insert]
  simpa using u

lemma outside_same (e : Fin 4 ↪ α) (H : CubeFamily α) :
    outside e (insert ∅ H) = outside e H := by simp [outside]

lemma to_small (c : Joined H) (s : OnlyTwo e H) (d : Deficit e H 1)
    (f : #(outside e H) ≤ 6) (a : ∅ ∈ H) : ∃ Z, Small e H 1 Z := by
  have v := internal c (s.triples.core_in c a) d (by decide)
  obtain ⟨Z,_,_,p⟩ := forced_cube c v d
  exact ⟨_,⟨⟨c,v,d,p⟩,s,f⟩⟩

theorem minimum_ground (c : Joined H) (s : OnlyTwo e H) (d : Deficit e H 1) :
    6 ≤ #(outside e H) := by
  by_contra! f
  have v : Deficit e (insert ∅ H) 1 := by
    by_cases h : ∅ ∈ H
    · rwa [insert_eq_of_mem h]
    exact fun i => (d.augment h i).trans (by decide)
  obtain ⟨Z,r⟩ := to_small (empty_joined c) s.augment v
    (by rw [outside_same];omega) (mem_insert_self ..)
  have l := r.exact_six
  rw [outside_same] at l
  omega

theorem six_external (c : Joined H) (s : OnlyTwo e H) (d : Deficit e H 1)
    (f : #(outside e H) ≤ 6) : 201 ≤ #H := by
  by_cases h : ∅ ∈ H
  · obtain ⟨_,r⟩ := to_small c s d f h
    exact r.minimum
  have w := gap_bound (empty_joined c) s.augment.triples (d.augment h) (by decide) (by
    rw [outside_same,show fresh (1+1) = 9 by decide +kernel]
    omega)
  rw [card_insert_of_notMem h] at w
  omega

theorem frontier_lower (c : Joined H) (s : OnlyTwo e H)
    (d : ∀ i, 2*#(H.filter (e i ∈ ·)) < #H) :
    6 ≤ #(outside e H) ∧
      (#(outside e H) ≤ 6 → 201 ≤ #H) ∧
      (#(outside e H) ≤ 7 → 153 ≤ #H) ∧ 137 ≤ #H := by
  have y := one_deficit d
  exact ⟨minimum_ground c s y,six_external c s y,seven_external c s.triples y,
    two_triples c s.triples y (by decide)⟩


end Frankl.NearOverlap
