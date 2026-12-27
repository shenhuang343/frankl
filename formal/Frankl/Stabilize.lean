module

public import Frankl.Support

/-!
# Normalising separating families before deleting largest avoiders

The compression adds a minimal column y above x, only where the resulting
row is new. The row omitting y alone already has a mate, so the operation
keeps the columns distinct. No minimal-counterexample hypothesis is used.
-/

@[expose] public section
namespace Frankl.Finite
open Finset

variable {α : Type*} [DecidableEq α]
variable {A : Finset (Finset α)} {i j x y z : α} {X Y : Finset α}

def bottomCol (A : Finset (Finset α)) (y : α) :=
  ∀ j, col A j ⊆ col A y → j = y

def liftRow (A : Finset (Finset α)) (x y : α) (X : Finset α) :=
  if x ∈ X ∧ insert y X ∉ A then insert y X else X

def liftRows (A : Finset (Finset α)) (x y : α) :=
  A.image (liftRow A x y)

theorem liftRow_inj (A : Finset (Finset α)) (x y : α) :
    Set.InjOn (liftRow A x y) ↑A := by
  have back (U : Finset α) (hu : U ∈ A) :
      (if liftRow A x y U ∈ A then liftRow A x y U else (liftRow A x y U).erase y) = U := by
    unfold liftRow
    split
    · next h =>
      have hyn : y ∉ U := fun t => h.2 (by rwa [insert_eq_of_mem t])
      rw [ite_eq_right h.2,erase_insert hyn]
    · rfl
  intro X hx Y hy e
  have h := back X hx
  rw [e] at h
  exact h.symm.trans (back Y hy)

lemma liftRow_keeps (A : Finset (Finset α)) (x y : α) (X : Finset α) :
    X ⊆ liftRow A x y X := by
  unfold liftRow
  split
  · exact subset_insert _ _
  · exact Subset.refl _

lemma liftRow_other (hne : i ≠ y) : i ∈ liftRow A x y X ↔ i ∈ X := by
  unfold liftRow
  split <;> simp [hne]

lemma liftRows_up (hx : X ∈ A) (hi : x ∈ X) : insert y X ∈ liftRows A x y := by
  by_cases hu : insert y X ∈ A
  · exact mem_image.mpr ⟨_,hu,by simp [liftRow,hu]⟩
  · exact mem_image.mpr ⟨_,hx,by simp [liftRow,hi,hu]⟩

theorem Separated.liftRows_closed (h : Separated A) (x y : α) :
    ∀ U ∈ liftRows A x y, ∀ V ∈ liftRows A x y, U ∪ V ∈ liftRows A x y := by
  intro U hU V hV
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hV
  have hu := h.closed _ hX _ hY
  unfold liftRow
  split
  · next a =>
    have hh : insert y (X ∪ Y) ∈ liftRows A x y := liftRows_up hu (mem_union_left _ a.1)
    split <;> simpa only [insert_union,union_insert,insert_idem] using hh
  · next a =>
    split
    · next b =>
      rw [union_insert]
      exact liftRows_up hu (mem_union_right _ b.1)
    · next b =>
      refine mem_image.mpr ⟨X ∪ Y,hu,ite_eq_right ?_⟩
      rintro ⟨hi,hn⟩
      rcases mem_union.mp hi with s|s
      · have hx : insert y X ∈ A := by_contra fun t => a ⟨s,t⟩
        exact hn (by rw [← insert_union]; exact h.closed _ hx _ hY)
      · have hy : insert y Y ∈ A := by_contra fun t => b ⟨s,t⟩
        exact hn (by rw [← union_insert]; exact h.closed _ hX _ hy)

/-- Every new column is covered by the image of a suitable old column. -/
theorem liftRows_cap {d : ℕ} (hy : col A y ⊆ col A x)
    (cap : ∀ i, #(col A i) ≤ d) (i : α) : #(col (liftRows A x y) i) ≤ d := by
  let z := if i = y then x else i
  have sub : col (liftRows A x y) i ⊆ (col A z).image (liftRow A x y) := by
    intro U hU
    obtain ⟨hu,hi⟩ := mem_filter.mp hU
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨X,mem_filter.mpr ⟨hX,?_⟩,rfl⟩
    by_cases e : i=y
    · rw [show z=x from ite_eq_left e]
      unfold liftRow at hi
      split at hi
      · next a => exact a.1
      · exact (mem_filter.mp (hy (mem_filter.mpr ⟨hX,e ▸ hi⟩))).2
    · rw [show z=i from ite_eq_right e]
      exact (liftRow_other e).mp hi
  exact (card_le_card sub).trans (card_image_le.trans (cap z))

variable [Fintype α]

lemma Separated.bottom_witness (h : Separated A) (hy : bottomCol A y) :
    ∃ C ∈ A, y ∉ C ∧ insert y C ∈ A ∧ ∀ j, j ≠ y → j ∈ C := by
  obtain ⟨C,hc,hi,sub⟩ := h.omitter y
  have hh (j : α) (ne : j ≠ y) : j ∈ C := by
    by_contra miss
    apply ne
    apply hy
    intro X hx
    obtain ⟨hxa,hxj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxa,not_not.mp (fun t => miss (sub _ hxa t hxj))⟩
  have e : insert y C = univ := by
    apply eq_univ_iff_forall.mpr
    intro j
    exact mem_insert.mpr (or_iff_not_imp_left.mpr (hh j))
  exact ⟨C,hc,hi,by rw [e]; exact h.univ_mem ⟨C,hc⟩,hh⟩

theorem Separated.liftRows_sep (h : Separated A) (hy : bottomCol A y) (x : α) :
    Separated (liftRows A x y) := by
  obtain ⟨C,hc,hi,hu,hh⟩ := h.bottom_witness hy
  have hk : C ∈ liftRows A x y := mem_image.mpr ⟨C,hc,by simp [liftRow,hu]⟩
  refine ⟨h.liftRows_closed _ _,?_,?_,?_⟩
  · intro i j e
    have same (U) (hU : U ∈ liftRows A x y) : i ∈ U ↔ j ∈ U := by
      have q := Iff.of_eq (congrArg (fun T => U ∈ T) e)
      simpa only [col,mem_filter,hU,true_and] using q
    by_cases a : i=y
    · by_contra ne
      exact hi (a ▸ (same C hk).mpr (hh j (by exact fun t => ne (a.trans t.symm))))
    by_cases b : j=y
    · exact (hi (b ▸ (same C hk).mp (hh i a))).elim
    apply h.distinct
    ext X
    simp only [col,mem_filter]
    refine and_congr_right fun hX => ?_
    have t := same _ (mem_image_of_mem (liftRow A x y) hX)
    rwa [liftRow_other a,liftRow_other b] at t
  · intro i
    obtain ⟨X,hX⟩ := h.active i
    obtain ⟨ha,hi'⟩ := mem_filter.mp hX
    exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ ha,liftRow_keeps _ _ _ _ hi'⟩⟩
  · intro i
    by_cases e : i=y
    · subst i
      exact ⟨C,mem_filter.mpr ⟨hk,hi⟩⟩
    obtain ⟨X,hX⟩ := h.missing i
    obtain ⟨ha,hi'⟩ := mem_filter.mp hX
    exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ ha,fun t => hi' ((liftRow_other e).mp t)⟩⟩


lemma Separated.descend (h : Separated A) (i : α) :
    ∃ y, col A y ⊆ col A i ∧ bottomCol A y := by
  classical
  let T := univ.filter fun j => col A j ⊆ col A i
  have hn : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩⟩
  obtain ⟨y,hy,hm⟩ := exists_min_image T (fun z => #(col A z)) hn
  have hi := (mem_filter.mp hy).2
  refine ⟨y,hi,?_⟩
  intro j hj
  have hmem : j ∈ T := mem_filter.mpr ⟨mem_univ _,Subset.trans hj hi⟩
  exact h.distinct (eq_of_subset_of_card_le hj (hm _ hmem))

def settled (A : Finset (Finset α)) :=
  ∀ y, bottomCol A y → ∀ x, col A y ⊆ col A x → ∀ X ∈ A, x ∈ X → insert y X ∈ A

def stars (A : Finset (Finset α)) :=
  ∀ i x z, i ≠ x → i ≠ z → col A i ⊆ col A x → col A i ⊆ col A z → x = z

theorem Separated.stars_of_settled (h : Separated A) (hs : settled A) :
    stars A := by
  intro i x z ne nx hix hiz
  obtain ⟨y,hy,hmin⟩ := h.descend i
  have step {a b} (ha : col A i ⊆ col A a) (hb : col A i ⊆ col A b)
      (nb : i ≠ b) : col A a ⊆ col A b := by
    have nby : b ≠ y := fun e => nb (by rw [e]; exact hmin i (e ▸ hb))
    intro X hX
    obtain ⟨hx,hxa⟩ := mem_filter.mp hX
    have hh := hs y hmin a (hy.trans ha) _ hx hxa
    have hh' := hb (hy (mem_filter.mpr ⟨hh,mem_insert_self _ _⟩))
    exact mem_filter.mpr ⟨hx,(mem_insert.mp (mem_filter.mp hh').2).resolve_left nby⟩
  exact h.distinct (Subset.antisymm (step hix hiz nx) (step hiz hix ne))

theorem Separated.stabilize {d : ℕ} (h : Separated A) (cap : ∀ i, #(col A i) ≤ d) :
    ∃ B : Finset (Finset α), Separated B ∧ #B = #A ∧
      (∀ i, #(col B i) ≤ d) ∧ stars B := by
  classical
  let candidates := (univ : Finset (Finset (Finset α))).filter
    fun B => Separated B ∧ #B = #A ∧ ∀ i, #(col B i) ≤ d
  have hm : candidates.Nonempty := ⟨A,mem_filter.mpr ⟨mem_univ _,h,rfl,cap⟩⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image candidates (fun B => ∑ X ∈ B, #X) hm
  obtain ⟨hb,he,hc⟩ := (mem_filter.mp hB).2
  refine ⟨B,hb,he,hc,hb.stars_of_settled ?_⟩
  intro y hy x hyx X hX hx
  by_contra hn
  have hsize : #(liftRows B x y) = #A := (card_image_iff.mpr (liftRow_inj B x y)).trans he
  have hm' : liftRows B x y ∈ candidates :=
    mem_filter.mpr ⟨mem_univ _,hb.liftRows_sep hy _,hsize,liftRows_cap hyx hc⟩
  have hlt := hmax _ hm'
  dsimp only [liftRows] at hlt
  rw [sum_image (liftRow_inj B x y)] at hlt
  apply hlt.not_gt
  apply sum_lt_sum (fun Y _ => card_le_card (liftRow_keeps B x y Y))
  refine ⟨X,hX,?_⟩
  have hnot : y ∉ X := fun t => hn (by rwa [insert_eq_of_mem t])
  simp [liftRow,hx,hn,card_insert_of_notMem hnot]


/-- After stabilization there are n+1 deletions. Every column misses
at most two deletions, and each surviving column has degree at most d-n. -/
theorem Separated.remove_top {d : ℕ} (h : Separated A) (hn : A.Nonempty)
    (cap : ∀ i, #(col A i) ≤ d) (hs : stars A) :
    ∃ D ⊆ A, #D = Fintype.card α + 1 ∧
      (∀ i, #(avoid D i) ≤ 2) ∧
      ∀ i, #(col (A \ D) i) + Fintype.card α ≤ d := by
  choose C ha hi sub using h.omitter
  have imp {a b : α} (hb : b ∉ C a) : col A b ⊆ col A a := by
    intro X hx
    obtain ⟨hxa,hxb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxa,not_not.mp (fun hh => hb (sub a X hxa hh hxb))⟩
  have inj : Function.Injective C := by
    intro a b e
    exact h.distinct (Subset.antisymm (imp (by rw [← e]; exact hi a))
      (imp (by rw [e]; exact hi b)))
  let D := insert (univ : Finset α) (univ.image C)
  have hd : D ⊆ A := by
    intro X hX
    rcases mem_insert.mp hX with e|s
    · rw [e]; exact h.univ_mem hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp s
    exact ha a
  have ht : (univ : Finset α) ∉ univ.image C := by
    intro k
    obtain ⟨a,_,e⟩ := mem_image.mp k
    exact hi a (by rw [e]; exact mem_univ _)
  have hc : #D = Fintype.card α + 1 := by
    unfold D
    rw [card_insert_of_notMem ht,card_image_of_injective _ inj,card_univ]
  have om {i X} (hx : X ∈ avoid D i) : ∃ a, C a = X ∧ col A i ⊆ col A a := by
    obtain ⟨hd',hm⟩ := mem_filter.mp hx
    rcases mem_insert.mp hd' with e|s
    · rw [e] at hm
      exact (hm (mem_univ _)).elim
    obtain ⟨a,_,rfl⟩ := mem_image.mp s
    exact ⟨a,rfl,imp hm⟩
  refine ⟨D,hd,hc,?_,?_⟩
  · intro i
    have few : #((avoid D i).erase (C i)) ≤ 1 := by
      apply card_le_one.mpr
      intro X hx Y hy
      obtain ⟨nx,sx⟩ := mem_erase.mp hx
      obtain ⟨ny,sy⟩ := mem_erase.mp hy
      obtain ⟨a,rfl,h1⟩ := om sx
      obtain ⟨b,rfl,h2⟩ := om sy
      exact congrArg C (hs i a b (fun e => nx (congrArg C e.symm))
        (fun e => ny (congrArg C e.symm)) h1 h2)
    have hh : C i ∈ avoid D i :=
      mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)),hi _⟩
    have eq := card_erase_add_one hh
    omega
  intro i
  obtain ⟨y,hiy,hy⟩ := h.extend i
  have few : avoid D y ⊆ {C y} := by
    intro X hx
    obtain ⟨a,rfl,h1⟩ := om hx
    exact mem_singleton.mpr (congrArg C (hy a h1).symm)
  have cnt : Fintype.card α ≤ #(col D y) := by
    have c := card_le_card few
    rw [card_singleton] at c
    have t : #(col D y) + #(avoid D y) = #D :=
      card_filter_add_card_filter_not (s := D) (fun X => y ∈ X)
    omega
  have h1 : col (A \ D) i ⊆ col A y := by
    intro X hx
    obtain ⟨hA,hi⟩ := mem_filter.mp hx
    exact hiy (mem_filter.mpr ⟨(mem_sdiff.mp hA).1,hi⟩)
  have h2 : col D y ⊆ col A y := by
    intro X hx
    obtain ⟨ha',hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hd ha',hi⟩
  have dis : Disjoint (col (A \ D) i) (col D y) :=
    disjoint_left.mpr fun _ hX hY =>
      (mem_sdiff.mp (mem_filter.mp hX).1).2 (mem_filter.mp hY).1
  have q := (card_le_card (union_subset h1 h2)).trans (cap y)
  rw [card_union_of_disjoint dis] at q
  exact (Nat.add_le_add_left cnt _).trans q

theorem Separated.trim {d : ℕ} (h : Separated A) (hn : A.Nonempty)
    (cap : ∀ i, #(col A i) ≤ d) :
    ∃ B : Finset (Finset α), Separated B ∧ #B = #A ∧ (∀ i, #(col B i) ≤ d) ∧
    ∃ D ⊆ B, #D = Fintype.card α + 1 ∧
      (∀ i, #(avoid D i) ≤ 2) ∧
      ∀ i, #(col (B \ D) i) + Fintype.card α ≤ d := by
  obtain ⟨B,hb,he,hc,hs⟩ := h.stabilize cap
  have hn' : B.Nonempty := card_pos.mp (by rw [he]; exact card_pos.mpr hn)
  exact ⟨B,hb,he,hc,hb.remove_top hn' hc hs⟩

end Frankl.Finite
