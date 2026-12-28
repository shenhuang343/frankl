module

public import Frankl.SixEdges

/-!
# Opposite maximum-degree points force a large common base

The three lower bases need not be linearly ordered. Removing both
opposite bases and the top leaves a union-closed triple.
-/
@[expose] public section
namespace Frankl.ForkBases
open Finset LocalWeights WeakBias BasePattern SixEdges

variable {α : Type*} [DecidableEq α] {F P : Finset (Finset α)}
  {V X H L N A B C M : Finset α} {i y z : α}

/-- Exactly the two indicated bases contain y. -/
def Peak (P : Finset (Finset α)) (M B : Finset α) (y : α) : Prop :=
  M ∈ P ∧ B ∈ P ∧ B ≠ M ∧ y ∈ M ∧ y ∈ B ∧ ∀ X ∈ P, y ∈ X → X = B ∨ X = M

lemma covers (hc : Joined F) (p : Peak (bases F i) M B y)
    (hh : H ∈ without F i) (yh : y ∈ H) (zh : z ∉ H) (zm : z ∈ M)
    (hx : X ∈ bases F i) (zx : z ∉ X) : H ∪ X = B := by
  have h := p.2.2.2.2.2 _ (mem_filter.mp (join hc hx hh)).1 (mem_union_left _ yh)
  exact h.resolve_right fun eq => (mem_union.mp (eq.symm ▸ zm : z ∈ H ∪ X)).elim zh zx

def CoversLow (P : Finset (Finset α)) (M B C : Finset α) : Prop :=
  B ≠ C ∧ ∀ X ∈ P, X ≠ M → X ≠ C → X ⊆ B

theorem forward (hc : Joined F) (p : Peak (bases F i) M B y)
    (q : Peak (bases F i) M C z)
    (hh : H ∈ without F i) (yh : y ∈ H) (zh : z ∉ H)
    (existsX : ∃ X ∈ bases F i, X ≠ M ∧ X ≠ C) : CoversLow (bases F i) M B C := by
  have allX (X) (hx : X ∈ bases F i) (xm : X ≠ M) (xc : X ≠ C) : H ∪ X = B := by
    apply covers hc p hh yh zh q.2.2.2.1 hx
    exact fun zx => (q.2.2.2.2.2 X hx zx).elim xc xm
  constructor
  · obtain ⟨X,hx,xm,xc⟩ := existsX
    have no : z ∉ X := fun zx => (q.2.2.2.2.2 X hx zx).elim xc xm
    intro e
    have := allX X hx xm xc
    exact (mem_union.mp ((this.trans e).symm ▸ q.2.2.2.2.1 : z ∈ H ∪ X)).elim zh no
  intro X hx xm xc
  exact (allX X hx xm xc) ▸ subset_union_right

omit [DecidableEq α] in
/-- The second use of the missed-maximum lemma can choose a different
point. Its ordinary base must nevertheless coincide with the first. -/
theorem backward {D : Finset α} {t : α}
    (p : Peak P M D t) (f : CoversLow P M B C) (g : CoversLow P M C D)
    (hb : B ∈ P) (bm : B ≠ M) : D = B := by
  have h := f.2 _ p.2.1 p.2.2.1 g.1.symm
  exact ((p.2.2.2.2.2 B hb (h p.2.2.2.2.1)).resolve_right bm).symm

def low (P : Finset (Finset α)) (M B C : Finset α) := ((P.erase M).erase B).erase C

lemma low_iff : X ∈ low P M B C ↔ X ≠ C ∧ X ≠ B ∧ X ≠ M ∧ X ∈ P := by
  simp only [low,mem_erase]

theorem low_size (p : Peak P M B y) (q : Peak P M C z) (f : CoversLow P M B C) :
    #(low P M B C) = #P - 3 := by
  have b := mem_erase.mpr ⟨p.2.2.1,p.2.1⟩
  have c := mem_erase.mpr ⟨f.1.symm,mem_erase.mpr ⟨q.2.2.1,q.2.1⟩⟩
  rw [low,card_erase_of_mem c,card_erase_of_mem b,card_erase_of_mem p.1]
  omega

lemma neither (p : Peak P M B y) (q : Peak P M C z)
    (h : X ∈ low P M B C) : y ∉ X ∧ z ∉ X := by
  obtain ⟨xc,xb,xm,hx⟩ := low_iff.mp h
  exact ⟨fun t => (p.2.2.2.2.2 _ hx t).elim xb xm,
    fun t => (q.2.2.2.2.2 _ hx t).elim xc xm⟩

theorem low_closed (hp : Joined P) (p : Peak P M B y) (q : Peak P M C z) :
    Joined (low P M B C) := by
  intro X hx Y hy
  have a := neither p q hx
  have b := neither p q hy
  have c : y ∉ X ∪ Y := fun h => (mem_union.mp h).elim a.1 b.1
  have d : z ∉ X ∪ Y := fun h => (mem_union.mp h).elim a.2 b.2
  exact low_iff.mpr ⟨fun e => d (e.symm ▸ q.2.2.2.2.1),fun e => c (e.symm ▸ p.2.2.2.2.1),
    fun e => c (e.symm ▸ p.2.2.2.1),hp X (low_iff.mp hx).2.2.2 Y (low_iff.mp hy).2.2.2⟩

lemma top (hp : Joined P) (ne : P.Nonempty) :
    ∃ A ∈ P, ∀ X ∈ P, X ⊆ A := by
  obtain ⟨A,ha,big⟩ := exists_max_image P card ne
  refine ⟨A,ha,fun X hx => ?_⟩
  have h := eq_of_subset_of_card_le subset_union_right (big (X ∪ A) (hp X hx A ha))
  exact h.symm ▸ subset_union_left

/-- The middle base need not contain the smallest one. -/
theorem three (hp : Joined P) (size : #P = 3) :
    ∃ A N L, P = {A,N,L} ∧ L ⊂ A ∧ N ⊂ A ∧ N ≠ L ∧ #L ≤ #N := by
  obtain ⟨A,ha,big⟩ := top hp (card_pos.mp (by omega))
  have pair : #(P.erase A) = 2 := by rw [card_erase_of_mem ha,size]
  obtain ⟨N,L,nl,eq⟩ := card_eq_two.mp pair
  have rest : P = insert A {N,L} := by rw [← eq,insert_erase ha]
  have cut (X) (hx : X ∈ ({N,L} : Finset (Finset α))) : X ⊂ A := by
    obtain ⟨ne,xp⟩ := mem_erase.mp (eq.symm ▸ hx : X ∈ P.erase A)
    exact Finset.ssubset_iff_subset_ne.mpr ⟨big X xp,ne⟩
  have n := cut N (by simp)
  have l := cut L (by simp)
  rcases le_total #L #N with h|h
  · exact ⟨A,N,L,rest,l,n,nl,h⟩
  exact ⟨A,L,N,by rw [rest]; ext X; simp only [mem_insert,mem_singleton]; tauto,n,l,nl.symm,h⟩


theorem size_stair (hc : Joined F) (many : 327 ≤ #(without F i))
    (six : #(bases F i) = 6) (hl : L ∈ bases F i) (hn : N ∈ bases F i)
    (na : N ⊂ A) (nl : N ≠ L) (le : #L ≤ #N) : 6 ≤ #L ∧ 7 ≤ #N ∧ 8 ≤ #A := by
  have l := BasePattern.rank (t := 5) hc hl ((card_le_card (filter_subset _ _)).trans six.le) (by omega)
  have no : ¬ N ⊆ L := fun h => nl (eq_of_subset_of_card_le h le)
  have below : above F i N ⊆ (bases F i).erase L := by
    intro X hx
    obtain ⟨h,s⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun e => no (e ▸ s),h⟩
  have b := card_le_card below
  rw [card_erase_of_mem hl,six] at b
  have n := BasePattern.rank (t := 6) hc hn b (by omega)
  have := card_lt_card na
  omega

lemma add_indicator (x : α) (h : A ∉ P) :
    degree (insert A P) x = degree P x + (if x ∈ A then 1 else 0) := by
  by_cases hx : x ∈ A
  · simp [degree,filter_insert,hx,h]
  simp [degree,filter_insert,hx]

lemma twice (f : CoversLow P M B C) (g : CoversLow P M C B)
    (ha : A ∈ low P M B C) : A ⊆ B ∧ A ⊆ C := by
  obtain ⟨ac,ab,am,ap⟩ := low_iff.mp ha
  exact ⟨f.2 A ap am ac,g.2 A ap am ab⟩

/-- The high multiplicity of points of A follows just from the six
distinct bases. Outside A only the numerical two-unit floor is used. -/
theorem profile (p : Peak P M B y) (q : Peak P M C z)
    (f : CoversLow P M B C) (g : CoversLow P M C B)
    (topM : ∀ X ∈ P, X ⊆ M) (lowEq : low P M B C = {A,N,L})
    (na : N ⊂ A) (la : L ⊂ A) (nl : N ≠ L)
    (a : α → ℕ) (x : α) (two : 2 ≤ a x) (base : degree P x ≤ a x) :
    2 + (if x ∈ A then 2 else 0) + (if x ∈ N then 1 else 0) +
      (if x ∈ L then 1 else 0) ≤ a x := by
  have ha : A ∈ low P M B C := by rw [lowEq]; simp
  obtain ⟨ab,ac⟩ := twice f g ha
  by_cases h : x ∈ A
  · have cb := mem_erase.mpr ⟨f.1.symm,mem_erase.mpr ⟨q.2.2.1,q.2.1⟩⟩
    have bb := mem_erase.mpr ⟨p.2.2.1,p.2.1⟩
    have restore : P = insert M (insert B (insert C (low P M B C))) := by
      rw [low,insert_erase cb,insert_erase bb,insert_erase p.1]
    have mc : M ∉ insert B (insert C (low P M B C)) := by
      simp [low,p.2.2.1.symm,q.2.2.1.symm]
    have bc : B ∉ insert C (low P M B C) := by simp [low,f.1]
    have cc : C ∉ low P M B C := by simp [low]
    have an : A ∉ ({N,L} : Finset (Finset α)) := by simp [na.ne.symm,la.ne.symm]
    rw [restore,add_indicator x mc,add_indicator x bc,add_indicator x cc,lowEq,
      add_indicator x an,add_indicator x (show N ∉ ({L} : Finset (Finset α)) by simpa using nl)] at base
    have one : degree {L} x = if x ∈ L then 1 else 0 := by
      simp only [degree,card_filter,sum_singleton]
    rw [one] at base
    simp only [ab h,ac h,topM B p.2.1 (ab h),h,↓reduceIte] at base ⊢
    omega
  have hn : x ∉ N := fun u => h (na.1 u)
  have hl : x ∉ L := fun u => h (la.1 u)
  simpa [h,hn,hl] using two

end Frankl.ForkBases
