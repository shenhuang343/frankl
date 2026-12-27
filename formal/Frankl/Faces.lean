module

public import Frankl.Loss
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Decomposing a downset into parallel faces
All points and all downsets are actual finite sets.
-/

@[expose] public section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α]

abbrev CubeFamily (α : Type*) := Finset (Finset α)

def IsIdeal (s : Finset α) (A : CubeFamily α) : Prop :=
  ∀ x ∈ A, x ⊆ s ∧ ∀ y ⊆ x, y ∈ A

/-- Number of neighbours of x outside A, for a downset and x ∈ A. -/
def exits (s : Finset α) (A : CubeFamily α) (x : Finset α) :=
  #(s.filter fun j => insert j x ∉ A)

def boundary (s : Finset α) (A : CubeFamily α) := ∑ x ∈ A, exits s A x

def shortfall (m : ℕ) (s : Finset α) (A : CubeFamily α) :=
  ∑ x ∈ A, (m - exits s A x)

def face₀ (s : Finset α) (A : CubeFamily α) :=
  s.powerset.filter fun x => x ∈ A

def face₁ (i : α) (s : Finset α) (A : CubeFamily α) :=
  s.powerset.filter fun x => insert i x ∈ A

variable {i : α} {s x : Finset α} {A : CubeFamily α}

@[simp] theorem mem_face₀ : x ∈ face₀ s A ↔ x ⊆ s ∧ x ∈ A := by
  simp only [face₀, mem_filter, mem_powerset]

@[simp] theorem mem_face₁ : x ∈ face₁ i s A ↔ x ⊆ s ∧ insert i x ∈ A := by
  simp only [face₁, mem_filter, mem_powerset]

theorem IsIdeal.low (h : IsIdeal (insert i s) A) : IsIdeal s (face₀ s A) := by
  intro x hx
  obtain ⟨hxs, hxa⟩ := mem_face₀.mp hx
  exact ⟨hxs, fun y hy => mem_face₀.mpr ⟨hy.trans hxs, (h x hxa).2 y hy⟩⟩

theorem IsIdeal.high (h : IsIdeal (insert i s) A) : IsIdeal s (face₁ i s A) := by
  intro x hx
  obtain ⟨hxs, hxa⟩ := mem_face₁.mp hx
  exact ⟨hxs, fun y hy => mem_face₁.mpr ⟨hy.trans hxs,
    (h _ hxa).2 _ (insert_subset_insert i hy)⟩⟩

theorem IsIdeal.nested (h : IsIdeal (insert i s) A) :
    face₁ i s A ⊆ face₀ s A := by
  intro x hx
  obtain ⟨hxs, hxa⟩ := mem_face₁.mp hx
  exact mem_face₀.mpr ⟨hxs, (h _ hxa).2 _ (subset_insert i x)⟩

omit [DecidableEq α] in
theorem IsIdeal.card (h : IsIdeal s A) : #A ≤ 2^#s := by
  rw [← card_powerset]
  exact card_le_card fun x hx => mem_powerset.mpr (h x hx).1

theorem IsIdeal.split (h : IsIdeal (insert i s) A) :
    A = face₀ s A ∪ (face₁ i s A).image (insert i) := by
  ext x
  rw [mem_union, mem_image]
  constructor
  · intro hx
    have sub := (h _ hx).1
    by_cases hi : i ∈ x
    · refine Or.inr ⟨x.erase i, mem_face₁.mpr ⟨?_, ?_⟩, insert_erase hi⟩
      · intro a ha
        exact (mem_insert.mp (sub (mem_of_mem_erase ha))).resolve_left
          (ne_of_mem_erase ha)
      · rwa [insert_erase hi]
    · exact Or.inl (mem_face₀.mpr ⟨fun a ha =>
        (mem_insert.mp (sub ha)).resolve_left (fun e => hi (e ▸ ha)), hx⟩)
  · rintro (hx|⟨y,hy,rfl⟩)
    · exact (mem_face₀.mp hx).2
    · exact (mem_face₁.mp hy).2

theorem IsIdeal.sum_split (h : IsIdeal (insert i s) A) (hi : i ∉ s)
    (f : Finset α → ℕ) :
    ∑ x ∈ A, f x = ∑ x ∈ face₀ s A, f x + ∑ x ∈ face₁ i s A, f (insert i x) := by
  have dis : Disjoint (face₀ s A) ((face₁ i s A).image (insert i)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx'
    exact hi ((mem_face₀.mp hx).1 (mem_insert_self i y))
  have inj : Set.InjOn (insert i) (↑(face₁ i s A) : Set (Finset α)) := by
    intro x hx y hy e
    have ex : i ∉ x := fun h' => hi ((mem_face₁.mp hx).1 h')
    have ey : i ∉ y := fun h' => hi ((mem_face₁.mp hy).1 h')
    have a := congrArg (fun z : Finset α => z.erase i) e
    simpa only [erase_insert ex, erase_insert ey] using a
  conv_lhs => rw [h.split]
  rw [sum_union dis, sum_image inj]

theorem IsIdeal.card_split (h : IsIdeal (insert i s) A) (hi : i ∉ s) :
    #A = #(face₀ s A) + #(face₁ i s A) := by
  simpa using h.sum_split hi (fun _ => 1)


theorem exits_zero (hi : i ∉ s) (hx : x ∈ face₀ s A) :
    exits (insert i s) A x =
      exits s (face₀ s A) x + if x ∈ face₁ i s A then 0 else 1 := by
  have sub := (mem_face₀.mp hx).1
  have e : (s.filter fun j => insert j x ∉ A) =
      (s.filter fun j => insert j x ∉ face₀ s A) := by
    refine filter_congr fun j hj => ?_
    simp only [mem_face₀, insert_subset_iff, hj, sub, true_and]
  unfold exits
  rw [filter_insert, e]
  have away : i ∉ (s.filter fun j => insert j x ∉ face₀ s A) :=
    fun h => hi (mem_filter.mp h).1
  by_cases h : insert i x ∈ A
  · rw [ite_eq_right (not_not.mpr h), ite_eq_left (mem_face₁.mpr ⟨sub, h⟩), Nat.add_zero]
  · rw [ite_eq_left h, ite_eq_right (show x ∉ face₁ i s A from fun hx' =>
      h (mem_face₁.mp hx').2), card_insert_of_notMem away]

theorem exits_one (hx : x ∈ face₁ i s A) :
    exits (insert i s) A (insert i x) = exits s (face₁ i s A) x := by
  obtain ⟨sub,h⟩ := mem_face₁.mp hx
  unfold exits
  rw [filter_insert, insert_idem, ite_eq_right (not_not.mpr h)]
  apply congrArg card
  apply filter_congr
  intro j hj
  simp only [mem_face₁, insert_subset_iff, hj, sub, true_and, insert_comm j i]

private theorem inside_count (h : IsIdeal (insert i s) A) :
    (∑ x ∈ face₀ s A, if x ∈ face₁ i s A then 1 else 0 : ℕ) = #(face₁ i s A) := by
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr h.nested]
  simp

theorem IsIdeal.boundary_split (h : IsIdeal (insert i s) A) (hi : i ∉ s) :
    boundary (insert i s) A + #(face₁ i s A) =
    boundary s (face₀ s A) + #(face₀ s A) + boundary s (face₁ i s A) := by
  have bot : ∑ x ∈ face₀ s A, exits (insert i s) A x +
      ∑ x ∈ face₀ s A, (if x ∈ face₁ i s A then 1 else 0) =
      ∑ x ∈ face₀ s A, (exits s (face₀ s A) x + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [exits_zero hi hx]
    split <;> omega
  rw [inside_count h, sum_add_distrib] at bot
  simp at bot
  unfold boundary
  rw [h.sum_split hi, sum_congr (s₁ := face₁ i s A) rfl (fun x hx => exits_one hx)]
  omega

/-- A missing point in the upper face creates one extra exit at its
counterpart in the lower face. Keep the better of the two resulting bounds. -/
theorem IsIdeal.shortfall_split (h : IsIdeal (insert i s) A) (hi : i ∉ s)
    (m : ℕ) :
    shortfall (m+1) (insert i s) A ≤
    min (shortfall (m+1) s (face₀ s A)) (shortfall m s (face₀ s A) + #(face₁ i s A)) +
      shortfall (m+1) s (face₁ i s A) := by
  unfold shortfall
  rw [h.sum_split hi]
  apply Nat.add_le_add
  · apply le_min
    · refine sum_le_sum fun x hx => ?_
      rw [exits_zero hi hx]
      omega
    · rw [← inside_count h, ← sum_add_distrib]
      refine sum_le_sum fun x hx => ?_
      rw [exits_zero hi hx]
      split <;> omega
  · refine sum_le_sum fun x hx => ?_
    rw [exits_one hx]

end Frankl
