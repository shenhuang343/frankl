module

public import Frankl.OverlapWitness

/-!
# All nonempty tags in a strict minimizer have size at least four
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

lemma Extremal.two_omitted (r : Extremal e H k) (p : part e H Z = cube)
    (k0 : 0 < k) (b : choices B) : 2 ≤ #(absent e H Z B) := by
  have y := r.capacity p B
  have d := (r.layout p).count B b
  have l : 2 ≤ #(group e H Z B) := by
    rw [d,runs]
    split <;> omega
  by_contra! h
  have v := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show #(absent e H Z B) ≤ 1 by omega)
  omega

lemma Pattern.forced (r : Pattern e H Z) (c : Joined H)
    (x : X ∈ group e H Z B) (d : B ≠ L) : absent e H Z L ⊆ X := by
  intro i h
  obtain ⟨Y,y,v⟩ := mem_biUnion.mp h
  obtain ⟨u,w⟩ := mem_sdiff.mp v
  rw [← r.cross c x y d] at u
  exact (mem_union.mp u).resolve_right w

lemma Extremal.two_supports (r : Extremal e H k) (p : part e H Z = cube)
    (k0 : 0 < k) (a : choices B) (b : choices L) (d : B ≠ L)
    (v : absent e H Z B ⊆ X) (u : absent e H Z L ⊆ X) : 4 ≤ #X := by
  have j := card_le_card (union_subset v u)
  rw [card_union_of_disjoint ((r.pattern p).disjoint r.closed d)] at j
  have f := r.two_omitted p k0 a
  have g := r.two_omitted p k0 b
  omega

theorem Extremal.wide (r : Extremal e H k) (k0 : 0 < k)
    (x : X ∈ tags e H) (w : X ≠ ∅) : 4 ≤ #X := by
  obtain ⟨Z,p⟩ := r.full
  have h := r.pattern p
  have m : choices middle := .inl rfl
  have a : choices wingL := .inr (.inl rfl)
  have b : choices wingR := .inr (.inr rfl)
  by_cases z : X = Z
  · subst X
    exact r.two_supports p k0 a b (by decide) (absent_sub ..) (absent_sub ..)
  have u := mem_others.mpr ⟨z,w,x⟩
  rcases r.shape p u with v|v|v
  · have d {L : Cells} := h.forced (L:=L) r.closed (mem_group.mpr ⟨u,v⟩)
    exact r.two_supports p k0 a b (by decide) (d (by decide)) (d (by decide))
  · have d {L : Cells} := h.forced (L:=L) r.closed (mem_group.mpr ⟨u,v⟩)
    exact r.two_supports p k0 m b (by decide) (d (by decide)) (d (by decide))
  have d {L : Cells} := h.forced (L:=L) r.closed (mem_group.mpr ⟨u,v⟩)
  exact r.two_supports p k0 m a (by decide) (d (by decide)) (d (by decide))



lemma Extremal.small_rows (r : Extremal e H k) (k0 : 0 < k) (x : X ∈ H) (d : #X ≤ 3) :
    X = ∅ ∨ X = left.map e ∨ X = right.map e := by
  have v : X ⊆ points e := by
    by_contra a
    have w := r.wide k0 (mem_image_of_mem (fun Y => Y \ points e) x)
      (mt sdiff_eq_empty_iff_subset.mp a)
    have t : #(X \ points e) ≤ #X := card_le_card sdiff_subset
    omega
  have u := mem_inter.mpr ⟨x,mem_powerset.mpr v⟩
  rw [exact_part.mp r.base] at u
  obtain ⟨T,t,rfl⟩ := mem_image.mp u
  rw [card_map] at d
  rcases (show ∀ T ∈ core, #T ≤ 3 → T = ∅ ∨ T = left ∨ T = right
    by decide) T t d with rfl|rfl|rfl <;> simp

theorem Extremal.only_triples (r : Extremal e H k) (k0 : 0 < k) :
    H.filter (fun X => #X = 3) = {left.map e,right.map e} := by
  ext X
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨x,v⟩
    exact (r.small_rows k0 x v.le).resolve_left (fun a => by rw [a,card_empty] at v;omega)
  rintro (rfl|rfl)
  · exact ⟨r.triples.1,by rw [card_map];decide⟩
  exact ⟨r.triples.2,by rw [card_map];decide⟩

theorem sharp_example [Infinite α] (e : Fin 4 ↪ α) :
    ∃ H, Joined H ∧ H.filter (fun X => #X = 3) = {left.map e,right.map e} ∧
      #H = 137 ∧ #(outside e H) = 8 ∧ ∀ t, #(H.filter (e t ∈ ·)) = 68 := by
  obtain ⟨H,r,n⟩ := sharp e 1
  exact ⟨H,r.closed,r.only_triples (by decide),r.size,n.trans fresh_first,r.all_counts⟩


end Frankl.TwoTriples
