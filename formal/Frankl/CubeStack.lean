module

public import Frankl.CubeMetric

/-!
# Counting edges and errors by parallel faces
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def stack (i : α) (A B : CubeFamily α) := A ∪ B.image (insert i)

omit [DecidableEq α] in
lemma off (hi : i ∉ V) (a : A ⊆ V.powerset) (x : X ∈ A) : i ∉ X :=
  fun u => hi (mem_powerset.mp (a x) u)

lemma independent (hi : i ∉ V) (a : A ⊆ V.powerset) (B : CubeFamily α) :
    Disjoint A (B.image (insert i)) := by
  apply disjoint_left.mpr
  intro X x y
  obtain ⟨Y,_,rfl⟩ := mem_image.mp y
  exact off hi a x (mem_insert_self ..)

lemma lift_inj (hi : i ∉ V) (a : A ⊆ V.powerset) :
    Set.InjOn (insert i) (↑A : Set (Finset α)) := by
  intro X x Y y eq
  simpa only [erase_insert (off hi a x),erase_insert (off hi a y)] using
    congrArg (fun Z => Z.erase i) eq

lemma stack_size (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    #(stack i A B) = #A + #B := by
  rw [stack,card_union_of_disjoint (independent hi a B),card_image_of_injOn (lift_inj hi b)]

theorem split (_hi : i ∉ V) (a : A ⊆ (insert i V).powerset) :
    A = stack i (face₀ V A) (face₁ i V A) := by
  ext X
  rw [stack,mem_union,mem_image]
  constructor
  · intro x
    have u := mem_powerset.mp (a x)
    by_cases g : i ∈ X
    · refine .inr ⟨X.erase i,mem_face₁.mpr ⟨?_,by rwa [insert_erase g]⟩,insert_erase g⟩
      intro j p
      exact (mem_insert.mp (u (mem_of_mem_erase p))).resolve_left (ne_of_mem_erase p)
    exact .inl (mem_face₀.mpr
      ⟨fun _ p => (mem_insert.mp (u p)).resolve_left (fun e => g (e ▸ p)),x⟩)
  rintro (y|⟨Y,y,rfl⟩)
  · exact (mem_face₀.mp y).2
  exact (mem_face₁.mp y).2

lemma meet_image (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    A.image (insert i) ∩ B.image (insert i) = (A ∩ B).image (insert i) := by
  ext X
  constructor
  · intro x
    obtain ⟨p,q⟩ := mem_inter.mp x
    obtain ⟨Y,y,rfl⟩ := mem_image.mp p
    obtain ⟨Z,z,e⟩ := mem_image.mp q
    have t := lift_inj hi (union_subset a b) (mem_union_right _ z) (mem_union_left _ y) e
    exact mem_image_of_mem _ (mem_inter.mpr ⟨y,t ▸ z⟩)
  intro x
  obtain ⟨Y,y,rfl⟩ := mem_image.mp x
  obtain ⟨p,q⟩ := mem_inter.mp y
  exact mem_inter.mpr ⟨mem_image_of_mem _ p,mem_image_of_mem _ q⟩

lemma meet_stack (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (p : P ⊆ V.powerset) (q : Q ⊆ V.powerset) :
    stack i A B ∩ stack i P Q = stack i (A ∩ P) (B ∩ Q) := by
  rw [stack,stack,stack,← meet_image hi b q]
  have x := disjoint_left.mp (independent hi a Q)
  have y := disjoint_left.mp (independent hi p B)
  ext X
  simp only [mem_inter,mem_union]
  specialize x (a := X)
  specialize y (a := X)
  tauto

theorem stack_dist (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (p : P ⊆ V.powerset) (q : Q ⊆ V.powerset) :
    dist (stack i A B) (stack i P Q) = dist A P + dist B Q := by
  have d := dist_balance (stack i A B) (stack i P Q)
  rw [meet_stack hi a b p q,stack_size hi a b,stack_size hi p q,
      stack_size hi (inter_subset_left.trans a) (inter_subset_left.trans b)] at d
  have := dist_balance A P
  have := dist_balance B Q
  omega

lemma lift_links (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    links A (B.image (insert i)) = #(A ∩ B) := by
  unfold links
  have e : (∑ X ∈ A, ∑ Y ∈ B.image (insert i), if dist X Y = 1 then 1 else 0) =
      ∑ X ∈ A, ∑ Y ∈ B, if X = Y then 1 else 0 := by
    apply sum_congr rfl
    intro X x
    rw [sum_image (lift_inj hi b)]
    refine sum_congr rfl fun Y y => ?_
    simp [opposite (off hi a x) (off hi b y),dist_zero]
  rw [e]
  simp

lemma lift_arcs (hi : i ∉ V) (a : A ⊆ V.powerset) :
    arcs (A.image (insert i)) = arcs A := by
  unfold arcs links
  rw [sum_image (lift_inj hi a)]
  apply sum_congr rfl
  intro X x
  rw [sum_image (lift_inj hi a)]
  refine sum_congr rfl fun Y y => ?_
  rw [fixed_bit (off hi a x) (off hi a y)]

theorem stack_arcs (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    arcs (stack i A B) = arcs A + arcs B + 2 * #(A ∩ B) := by
  rw [stack,arcs_union (independent hi a B),lift_arcs hi b,lift_links hi a b]


omit [DecidableEq α] in
lemma tiny (a : A ⊆ (∅ : Finset α).powerset) : A = ∅ ∨ A = {∅} := by
  by_cases n : A.Nonempty
  · right
    have z := card_le_card a
    simp at z
    have t := n.card_pos
    have e := eq_of_subset_of_card_le a (by simpa using t)
    simpa using e
  exact .inl (not_nonempty_iff_eq_empty.mp n)

theorem edge_max (a : A ⊆ V.powerset) : arcs A ≤ 2 * Frankl.F #A := by
  induction V using Finset.induction_on generalizing A with
  | empty =>
    rcases tiny a with rfl|rfl <;> simp [arcs_zero,arcs_one]
  | @insert i V hi ih =>
    have p : face₀ V A ⊆ V.powerset := filter_subset ..
    have q : face₁ i V A ⊆ V.powerset := filter_subset ..
    rw [split hi a,stack_arcs hi p q,stack_size hi p q]
    have g := F_join #(face₀ V A) #(face₁ i V A)
    have v : #(face₀ V A ∩ face₁ i V A) ≤ min #(face₀ V A) #(face₁ i V A) :=
      le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
    have := ih p
    have := ih q
    omega

end Frankl.EdgeStability
