module

public import Frankl.Arrows
public import Frankl.Finite

/-!
# Counting the columns of a separating family

Use a row of maximum cardinality among those avoiding a given column.
All rows in the count are members of the original family.
-/

@[expose] public section
namespace Frankl.Finite
open Finset

variable {α : Type*} [DecidableEq α]
variable {A : Finset (Finset α)} {i j x y : α}

def col (A : Finset (Finset α)) (i : α) := A.filter (i ∈ ·)
def avoid (A : Finset (Finset α)) (i : α) := A.filter (i ∉ ·)
def maximal (A : Finset (Finset α)) (i : α) :=
  ∀ j, col A i ⊆ col A j → i = j

structure Separated (A : Finset (Finset α)) : Prop where
  closed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A
  distinct : Function.Injective (col A)
  active : ∀ i, (col A i).Nonempty
  missing : ∀ i, (avoid A i).Nonempty

lemma Separated.omitter (h : Separated A) (i : α) :
    ∃ C ∈ A, i ∉ C ∧ ∀ X ∈ A, i ∉ X → X ⊆ C := by
  obtain ⟨C,hc,hmax⟩ := exists_max_image (avoid A i) card (h.missing i)
  obtain ⟨hca,hi⟩ := mem_filter.mp hc
  refine ⟨C,hca,hi,?_⟩
  intro X hx hix
  have hu : X ∪ C ∈ avoid A i :=
    mem_filter.mpr ⟨h.closed _ hx _ hca, by simp [hi,hix]⟩
  have he : C = X ∪ C := eq_of_subset_of_card_le subset_union_right (hmax _ hu)
  exact he.symm ▸ (show X ⊆ X ∪ C from subset_union_left)

lemma Separated.max_of_largest (h : Separated A)
    (largest : ∀ j, #(col A j) ≤ #(col A i)) : maximal A i := by
  intro j hj
  exact h.distinct (eq_of_subset_of_card_le hj (largest j))

variable [Fintype α]

lemma Separated.univ_mem (h : Separated A) (hne : A.Nonempty) : univ ∈ A := by
  obtain ⟨T,ht,hmax⟩ := exists_max_image A card hne
  have he : T = univ := by
    apply eq_univ_iff_forall.mpr
    intro i
    obtain ⟨X,hx⟩ := h.active i
    obtain ⟨ha,hi⟩ := mem_filter.mp hx
    have hz : T = T ∪ X :=
      eq_of_subset_of_card_le subset_union_left (hmax _ (h.closed _ ht _ ha))
    rw [hz]
    exact mem_union_right _ hi
  exact he ▸ ht

lemma Separated.extend (h : Separated A) (i : α) :
    ∃ y, col A i ⊆ col A y ∧ maximal A y := by
  classical
  let T := univ.filter fun j => col A i ⊆ col A j
  have hn : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩⟩
  obtain ⟨y,hy,hm⟩ := exists_max_image T (fun z => #(col A z)) hn
  have hiy := (mem_filter.mp hy).2
  refine ⟨y,hiy,?_⟩
  intro j hj
  have hmem : j ∈ T := mem_filter.mpr ⟨mem_univ _,Subset.trans hiy hj⟩
  exact h.distinct (eq_of_subset_of_card_le hj (hm _ hmem))

/-- A maximal column contains a set of q designated rows. For any other
maximal column, at most one designated row avoids that column. -/
theorem Separated.designated (h : Separated A) (hy : maximal A y) :
    ∃ T ⊆ col A y, #T = Fintype.card α ∧
      ∀ x, maximal A x → #(T ∩ avoid A x) ≤ 1 := by
  choose C ha hi sub using h.omitter
  have imp {a b : α} (hb : b ∉ C a) : col A b ⊆ col A a := by
    intro X hx
    obtain ⟨hxa,hxb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxa,not_not.mp (fun hh => hb (sub a X hxa hh hxb))⟩
  have inj : Function.Injective C := by
    intro a b e
    exact h.distinct (Subset.antisymm (imp (by rw [← e]; exact hi a))
      (imp (by rw [e]; exact hi b)))
  let T := insert (univ : Finset α) ((univ.erase y).image C)
  have ht : univ ∉ (univ.erase y).image C := by
    intro k
    obtain ⟨a,_,hc⟩ := mem_image.mp k
    exact hi a (by rw [hc]; exact mem_univ _)
  refine ⟨T,?_,?_,?_⟩
  · intro X hx
    rcases mem_insert.mp hx with he|he
    · rw [he]
      exact mem_filter.mpr ⟨h.univ_mem ⟨C y,ha y⟩, mem_univ _⟩
    obtain ⟨i,hy',rfl⟩ := mem_image.mp he
    refine mem_filter.mpr ⟨ha _,?_⟩
    by_contra k
    exact (mem_erase.mp hy').1 (hy _ (imp k)).symm
  · unfold T
    rw [card_insert_of_notMem ht, card_image_of_injective _ inj,
      card_erase_add_one (mem_univ y), card_univ]
  · intro x hx
    have only : T ∩ avoid A x ⊆ {C x} := by
      intro X hX
      obtain ⟨hT,hA⟩ := mem_inter.mp hX
      have miss := (mem_filter.mp hA).2
      rcases mem_insert.mp hT with he|he
      · rw [he] at miss
        exact (miss (mem_univ _)).elim
      obtain ⟨a,_,rfl⟩ := mem_image.mp he
      exact mem_singleton.mpr (congrArg C (hx _ (imp miss)).symm)
    simpa only [card_singleton] using card_le_card only

theorem Separated.avoid_count (h : Separated A)
    (largest : ∀ j, #(col A j) ≤ #(col A x)) (i : α) :
    #(col (avoid A x) i) + Fintype.card α ≤ #(col A x) + 1 := by
  obtain ⟨y,hiy,hy⟩ := h.extend i
  obtain ⟨T,ht,ct,one⟩ := h.designated hy
  let F := col (avoid A x) i
  have hf : F ⊆ col A y := by
    intro X hx
    obtain ⟨ha,hi⟩ := mem_filter.mp hx
    exact hiy (mem_filter.mpr ⟨(mem_filter.mp ha).1,hi⟩)
  have hi : T ∩ F ⊆ T ∩ avoid A x :=
    inter_subset_inter (Subset.refl T) (filter_subset _ _)
  calc
    _ = #T + #F := by rw [ct, add_comm]
    _ = #(T ∪ F) + #(T ∩ F) := (card_union_add_card_inter T F).symm
    _ ≤ _ := Nat.add_le_add ((card_le_card (union_subset ht hf)).trans (largest y))
      ((card_le_card hi).trans (one x (h.max_of_largest largest)))

/-- Minimality of the frequency is used only for the family avoiding x;
the premise is written without division in the natural numbers. -/
theorem Separated.support_bound (h : Separated A) (hn : 0 < #A)
    (largest : ∀ j, #(col A j) ≤ #(col A x))
    (restriction : ∃ i, #(col A x)*#(avoid A x) ≤ #A*#(col (avoid A x) i)) :
    Fintype.card α ≤ 1 + #(col A x)^2 / #A := by
  obtain ⟨i,hi⟩ := restriction
  have hs : #(col A x) + #(avoid A x) = #A :=
    card_filter_add_card_filter_not (s := A) (fun X => x ∈ X)
  have ha := h.avoid_count largest i
  have step : (Fintype.card α - 1) * #A ≤ #(col A x)^2 := by
    have h' := Nat.mul_le_mul_left (#A) ha
    have k := congrArg (fun y => #(col A x)*y) hs
    rw [Nat.sub_mul, one_mul]
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith only [k, h', hi]
  have := (Nat.le_div_iff_mul_le hn).mpr step
  omega

omit [Fintype α] in
theorem Separated.singleton_half (h : Separated A) (single : {x} ∈ A) :
    #A ≤ 2 * #(col A x) := by
  let f := fun X : Finset α => X ∪ {x}
  have emb : (avoid A x).image f ⊆ col A x := by
    intro X hX
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    exact mem_filter.mpr ⟨h.closed _ (mem_filter.mp hY).1 _ single, by simp [f]⟩
  have cancel (X) (hX : X ∈ avoid A x) : (f X).erase x = X := by
    have hnot := (mem_filter.mp hX).2
    ext a
    by_cases he : a=x
    · simp [he, hnot]
    · simp [f,he]
  have inj : Set.InjOn f ↑(avoid A x) := by
    intro X hX Y hY hXY
    exact (cancel X hX).symm.trans ((congrArg (fun z => z.erase x) hXY).trans (cancel Y hY))
  have hc : #(col A x) + #(avoid A x) = #A :=
    card_filter_add_card_filter_not (s := A) (fun X => x ∈ X)
  have hh := card_le_card emb
  rw [card_image_iff.mpr inj] at hh
  omega

theorem Separated.support_space (h : Separated A)
    (small : ∀ i, 2*#(col A i) < #A) : #A + Fintype.card α ≤ 2^Fintype.card α := by
  let T := (univ : Finset α).image (fun i => ({i} : Finset α))
  have inj : Function.Injective (fun i => ({i} : Finset α)) := by
    intro i j he
    simpa using he
  have dis : Disjoint A T := by
    apply disjoint_left.mpr
    intro X hX hT
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    exact (small i).not_ge (h.singleton_half hX)
  have cap : A ∪ T ⊆ (univ : Finset α).powerset :=
    fun X _ => mem_powerset.mpr (subset_univ X)
  have ht : #T = Fintype.card α := (card_image_of_injective _ inj).trans card_univ
  have hh := card_le_card cap
  rwa [card_union_of_disjoint dis, ht, card_powerset, card_univ] at hh



/-- Combined count under minimality amongst union-closed subfamilies.
Repeated and empty columns have already been removed. -/
theorem minimal_count (hn : 2 ≤ #A)
    (closed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (distinct : Function.Injective (col A)) (active : ∀ i, (col A i).Nonempty)
    (largest : ∀ j, #(col A j) ≤ #(col A x))
    (below : 2 * #(col A x) < #A)
    (minimal : ∀ F ⊆ A, 2 ≤ #F → (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
      ∃ i, #(col A x) * #F ≤ #A * #(col F i)) :
    Fintype.card α ≤ 1 + #(col A x)^2 / #A ∧
    #A + Fintype.card α ≤ 2^Fintype.card α := by
  have enough (i : α) : 2 ≤ #(avoid A i) := by
    have h : #(col A i) + #(avoid A i) = #A :=
      card_filter_add_card_filter_not (s := A) (fun X => i ∈ X)
    have h' := largest i
    omega
  have sep : Separated A :=
    ⟨closed,distinct,active,fun i => card_pos.mp (lt_of_lt_of_le (by decide) (enough i))⟩
  refine ⟨sep.support_bound (by omega) largest ?_,sep.support_space ?_⟩
  · apply minimal (avoid A x) (filter_subset _ _) (enough x)
    intro X hX Y hY
    obtain ⟨a,c⟩ := mem_filter.mp hX
    obtain ⟨b,d⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨closed _ a _ b, by simp [c,d]⟩
  · intro i
    have h := largest i
    omega

end Frankl.Finite
