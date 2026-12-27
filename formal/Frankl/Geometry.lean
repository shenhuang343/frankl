module

public import Frankl.Faces

/-!
# Edge isoperimetry, with the first two exit shortfalls
No hypotheses are made on the dimension other than finiteness.
-/

@[expose] public section
namespace Frankl
open Finset
variable {α : Type*} [DecidableEq α] {s : Finset α} {A : CubeFamily α}

theorem IsIdeal.profile (h : IsIdeal s A) :
    (#s * #A ≤ boundary s A + 2*F #A) ∧
    (#s * #A + shortfall 1 s A ≤ boundary s A + 2*F #A + oneLoss (2^#s) #A) ∧
    (#s * #A + shortfall 2 s A ≤ boundary s A + 2*F #A + twoLoss (2^#s) #A) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have bound := h.card
    simp only [card_empty, pow_zero] at bound
    simp [boundary, shortfall, exits, oneLoss, twoLoss]
    omega
  | @insert i s hi ih =>
    have cl := h.low.card
    have le := card_le_card h.nested
    have split := h.boundary_split hi
    have first := h.shortfall_split hi 0
    have zer : shortfall 0 s (face₀ s A) = 0 := by simp [shortfall]
    rw [zer, Nat.zero_add, Nat.zero_add] at first
    have second := h.shortfall_split hi 1
    norm_num at second
    have eq := h.card_split hi
    obtain ⟨edgeA,oneA,twoA⟩ := ih h.low
    obtain ⟨edgeB,oneB,twoB⟩ := ih h.high
    have cmp := F_join #(face₀ s A) #(face₁ i s A)
    rw [min_eq_right le] at cmp
    have one := oneLoss_split #s _ _ le cl
    have two := twoLoss_split #s _ _ le cl
    rw [card_insert_of_notMem hi, eq, Nat.succ_mul, Nat.mul_add]
    exact ⟨by omega, by omega, by omega⟩

theorem IsIdeal.edge_bound (h : IsIdeal s A) :
    #s * #A ≤ boundary s A + 2*F #A := h.profile.1

theorem IsIdeal.interior_bound (h : IsIdeal s A) (small : 2*#A ≤ 2^#s) :
    #s * #A + shortfall 1 s A ≤ boundary s A + 2*F #A := by
  simpa only [oneLoss, Nat.sub_eq_zero_of_le small, Nat.add_zero] using h.profile.2.1

theorem IsIdeal.two_exit_bound (h : IsIdeal s A) (small : 2*#A ≤ 2^#s) :
    #s * #A + shortfall 2 s A ≤ boundary s A + 2*F #A + (2*#A-2^#s/2) := by
  simpa only [oneLoss, twoLoss, Nat.sub_eq_zero_of_le small, Nat.zero_add] using h.profile.2.2


/-- The rigidity implication needed at the empty-prefix stop. -/
theorem IsIdeal.misses_coordinate (h : IsIdeal s A) (hn : s.Nonempty)
    (small : 2*#A ≤ 2^#s) (optimal : boundary s A + 2*F #A = #s * #A) :
    ∃ i ∈ s, ∀ x ∈ A, i ∉ x := by
  by_contra! support
  obtain ⟨j,hj⟩ := hn
  obtain ⟨x,hx,_⟩ := support j hj
  have bottom := (h x hx).2 ∅ (empty_subset _)
  have empty : (s.filter fun i => insert i (∅ : Finset α) ∉ A) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,hbad⟩ := mem_filter.mp hi
    obtain ⟨y,hy,hiy⟩ := support i hi
    exact hbad ((h y hy).2 _ (insert_subset_iff.mpr ⟨hiy, empty_subset _⟩))
  have large : 1 ≤ shortfall 1 s A := by
    have a := single_le_sum (f := fun x => 1 - exits s A x)
      (fun _ _ => Nat.zero_le _) bottom
    simpa only [shortfall, exits, empty, card_empty, Nat.sub_zero] using a
  have bound := h.interior_bound small
  omega

end Frankl
