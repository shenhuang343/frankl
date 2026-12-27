module

public import Frankl.Geometry

/-!
# Incoming edges on increasing supports
We compress two copies of a set at once via union and intersection.
-/

@[expose] public section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {s x : Finset α} {i j : α}
variable {A B : CubeFamily α}

/-- Closed under additions from a prescribed set of directions. -/
def Rising (s : Finset α) (A : CubeFamily α) : Prop :=
  ∀ x ∈ A, ∀ i ∈ s, insert i x ∈ A

def enter (A : CubeFamily α) (x : Finset α) (j : α) : ℕ :=
  if x ∉ A ∧ insert j x ∈ A then 1 else 0

/-- Each oriented edge is counted at its lower endpoint. -/
def incoming (s : Finset α) (A : CubeFamily α) : ℕ :=
  ∑ x ∈ s.powerset, ∑ j ∈ s, enter A x j

def raiseFace (i : α) (A : CubeFamily α) : CubeFamily α := A ∪ A.image (insert i)
def trimFace (i : α) (A : CubeFamily α) : CubeFamily α := A.filter fun x => insert i x ∈ A

@[simp] theorem mem_trim : x ∈ trimFace i A ↔ x ∈ A ∧ insert i x ∈ A := mem_filter

theorem mem_raise_zero (hi : i ∉ x) : x ∈ raiseFace i A ↔ x ∈ A := by
  refine ⟨fun hx => ?_, fun hx => mem_union_left _ hx⟩
  rcases mem_union.mp hx with h|h
  · exact h
  · obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact (hi (mem_insert_self _ _)).elim

theorem mem_raise_one (hi : i ∉ x) :
    insert i x ∈ raiseFace i A ↔ insert i x ∈ A ∨ x ∈ A := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases mem_union.mp h with h|h
    · exact .inl h
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      by_cases e : i ∈ y
      · rw [insert_eq_of_mem e] at he
        exact .inl (he ▸ hy)
      · have := congrArg (fun w : Finset α => w.erase i) he
        have xy : y = x := by simpa only [erase_insert hi,erase_insert e] using this
        exact .inr (xy ▸ hy)
  · exact h.elim (fun h => mem_union_left _ h)
      (fun h => mem_union_right _ (mem_image_of_mem _ h))

theorem both_subset (h : A ⊆ B) (hb : Rising s B) (hi : i ∈ s) :
    raiseFace i A ⊆ B ∧ trimFace i A ⊆ B := by
  refine ⟨?_, fun x hx => h (mem_trim.mp hx).1⟩
  intro x hx
  rcases mem_union.mp hx with hy|hy
  · exact h hy
  · obtain ⟨y,hrow,rfl⟩ := mem_image.mp hy
    exact hb _ (h hrow) _ hi

theorem Rising.both (h : Rising s A) (i : α) :
    Rising (insert i s) (raiseFace i A) ∧ Rising (insert i s) (trimFace i A) := by
  constructor
  · intro x hx j hj
    rcases mem_union.mp hx with hmem|himage
    · rcases mem_insert.mp hj with rfl|hj
      · exact mem_union_right _ (mem_image_of_mem _ hmem)
      · exact mem_union_left _ (h x hmem j hj)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp himage
      rcases mem_insert.mp hj with rfl|hj
      · rw [insert_idem]
        exact mem_union_right _ (mem_image_of_mem _ hy)
      · rw [insert_comm]
        exact mem_union_right _ (mem_image_of_mem _ (h y hy j hj))
  · intro x hx j hj
    obtain ⟨h₀,h₁⟩ := mem_trim.mp hx
    rw [mem_trim]
    rcases mem_insert.mp hj with rfl|hj
    · simpa only [insert_idem, and_self] using h₁
    · rw [insert_comm i j]
      exact ⟨h _ h₀ _ hj, h _ h₁ _ hj⟩

theorem paired_sum (hi : i ∈ s) (g : Finset α → ℕ) :
    ∑ x ∈ s.powerset, g x =
    ∑ x ∈ (s.erase i).powerset, (g x + g (insert i x)) := by
  rw [sum_add_distrib]
  have inj : Set.InjOn (insert i) (↑(s.erase i).powerset : Set (Finset α)) := by
    intro x hx y hy e
    have ex : i ∉ x := fun h => notMem_erase i s ((mem_powerset.mp hx) h)
    have ey : i ∉ y := fun h => notMem_erase i s ((mem_powerset.mp hy) h)
    have := congrArg (fun w : Finset α => w.erase i) e
    simpa only [erase_insert ex, erase_insert ey] using this
  have dis : Disjoint (s.erase i).powerset ((s.erase i).powerset.image (insert i)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact notMem_erase i s ((mem_powerset.mp hx) (mem_insert_self _ _))
  have e := powerset_insert (s.erase i) i
  rw [insert_erase hi] at e
  rw [e, sum_union dis, sum_image inj]


theorem vertical_and_horizontal (A : CubeFamily α) (hi : i ∉ x) (j : α) :
    enter (raiseFace i A) x j + enter (raiseFace i A) (insert i x) j +
      (enter (trimFace i A) x j + enter (trimFace i A) (insert i x) j) ≤
    2 * (enter A x j + enter A (insert i x) j) := by
  by_cases e : i = j
  · subst j
    by_cases l : x ∈ A <;> by_cases u : insert i x ∈ A <;>
      simp [enter, mem_raise_zero hi, mem_raise_one hi, l, u]
  · have h' : i ∉ insert j x := by simp [e,hi]
    simp only [enter, insert_comm j i, mem_raise_zero hi, mem_raise_zero h',
      mem_raise_one hi, mem_raise_one h', mem_trim, insert_idem]
    by_cases a : x ∈ A <;> by_cases b : insert i x ∈ A <;>
      by_cases c : insert j x ∈ A <;> by_cases d : insert i (insert j x) ∈ A <;>
        simp [a,b,c,d]

theorem incoming_compression (A : CubeFamily α) (hi : i ∈ s) :
    incoming s (raiseFace i A) + incoming s (trimFace i A) ≤ 2 * incoming s A := by
  unfold incoming
  rw [paired_sum hi, paired_sum (g := fun x => ∑ j ∈ s, enter (trimFace i A) x j) hi,
      paired_sum (g := fun x => ∑ j ∈ s, enter A x j) hi, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro x hx
  simp only [← sum_add_distrib, mul_sum]
  have hi' : i ∉ x := fun h => notMem_erase i s ((mem_powerset.mp hx) h)
  exact sum_le_sum (fun j _ => vertical_and_horizontal _ hi' j)

theorem mass_compression (h : A ⊆ s.powerset) (hi : i ∈ s) :
    #(raiseFace i A) + #(trimFace i A) = 2*#A := by
  have rise : Rising s s.powerset :=
    fun _ hx _ hj => mem_powerset.mpr (insert_subset_iff.mpr ⟨hj,mem_powerset.mp hx⟩)
  obtain ⟨hu,hv⟩ := both_subset h rise hi
  have card_pair (D : CubeFamily α) (hd : D ⊆ s.powerset) :
      #D = ∑ x ∈ (s.erase i).powerset,
        ((if x ∈ D then 1 else 0) + if insert i x ∈ D then 1 else 0) := by
    rw [← paired_sum hi (fun x => if x ∈ D then 1 else 0),
      sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hd]
    simp
  rw [card_pair _ hu,card_pair _ hv, card_pair _ h, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hi' : i ∉ x := fun h => notMem_erase i s ((mem_powerset.mp hx) h)
  by_cases l : x ∈ A <;> by_cases u : insert i x ∈ A <;>
    simp [mem_raise_zero hi',mem_raise_one hi', l, u]


/-- A rational lower bound checked only on increasing subfamilies extends
to every subset of an increasing support. The recursion runs over unused
directions, so neither compactness nor a tie-breaking convention is needed. -/
theorem cut_extension {s : Finset α} {B : CubeFamily α} {u v : ℕ}
    (hs : B ⊆ s.powerset) (hb : Rising s B)
    (test : ∀ C ⊆ B, Rising s C → u*#C ≤ v*incoming s C) :
    ∀ A ⊆ B, u*#A ≤ v*incoming s A := by
  have step (t : Finset α) (ht : t ⊆ s) :
      ∀ A ⊆ B, Rising (s \ t) A → u*#A ≤ v*incoming s A := by
    induction t using Finset.induction_on with
    | empty => simpa using test
    | @insert i t hit ih =>
      intro A ha rise
      have his := ht (mem_insert_self i t)
      specialize ih ((subset_insert _ _).trans ht)
      obtain ⟨hl,hr⟩ := both_subset ha hb his
      obtain ⟨left,right⟩ := rise.both i
      have e : insert i (s \ insert i t) = s \ t := by
        ext j
        by_cases eq : j = i <;> simp [eq, his, hit]
      rw [e] at left right
      have bound := Nat.add_le_add (ih _ hl left) (ih _ hr right)
      rw [← Nat.mul_add, ← Nat.mul_add, mass_compression (ha.trans hs) his] at bound
      replace bound := bound.trans (Nat.mul_le_mul_left v (incoming_compression A his))
      rw [Nat.mul_left_comm u 2, Nat.mul_left_comm v 2] at bound
      omega
  intro A h
  exact step s (Subset.rfl) A h (by simp [Rising])

theorem incoming_eq_boundary (s : Finset α) (A : CubeFamily α) :
    incoming s A = boundary s (s.powerset \ A) := by
  unfold incoming boundary
  rw [show s.powerset \ A = s.powerset.filter (fun x => x ∉ A) by
    ext; simp, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  by_cases a : x ∈ A
  · simp [enter,a]
  · rw [ite_eq_left a]
    have h1 : ∀ j ∈ s, insert j x ∈ s.powerset :=
      fun _ hj => mem_powerset.mpr (insert_subset_iff.mpr ⟨hj,mem_powerset.mp hx⟩)
    unfold exits
    simp only [enter, a, sum_boole, Nat.cast_id]
    apply congrArg card
    exact filter_congr fun j hj => by simp [h1 j hj]

theorem Rising.complement (h : Rising s A) : IsIdeal s (s.powerset \ A) := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  have sub := mem_powerset.mp h1
  refine ⟨sub, fun y hy => mem_sdiff.mpr ⟨mem_powerset.mpr (hy.trans sub), ?_⟩⟩
  intro ha
  apply h2
  have extend (t : Finset α) (ht : t ⊆ s) : t ∪ y ∈ A := by
    induction t using Finset.induction_on with
    | empty => simpa using ha
    | @insert i t _ ih =>
      rw [insert_union]
      exact h _ (ih ((subset_insert _ _).trans ht)) _ (ht (mem_insert_self _ _))
  simpa only [union_eq_left.mpr hy] using extend x sub


/-- The scalar tests appear only at integral sizes. The complement is
used so that the finite downset bound applies with its actual cardinality. -/
theorem cut_bound {u v : ℕ} (hs : B ⊆ s.powerset) (hb : Rising s B)
    (test : ∀ k ≤ #B, u*k + v*(2*F (2^#s-k)) ≤ v*(#s*(2^#s-k)))
    (ha : A ⊆ B) : u * #A ≤ v * incoming s A := by
  refine cut_extension hs hb ?_ A ha
  intro C sub r
  have bound := r.complement.edge_bound
  rw [card_sdiff_of_subset (sub.trans hs),card_powerset] at bound
  have h := test _ (card_le_card sub)
  have l := Nat.mul_le_mul_left v bound
  rw [Nat.mul_add] at l
  rw [incoming_eq_boundary]
  exact Nat.le_of_add_le_add_right (h.trans l)

end Frankl
