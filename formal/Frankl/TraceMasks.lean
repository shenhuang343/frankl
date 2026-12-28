module

public import Frankl.StoppedFibre

/-!
# Complements of complete edges

For a missing row X, let B be its complement in M. Intersecting B with
any complement of a base gives another such complement. This file proves
the restriction to principal ideals, provides a representative column for
each nonzero node having a greatest strict predecessor, and proves that
these columns separate all possible masks.
-/
@[expose] public section
namespace Frankl.TraceMasks
open Finset BasePattern

variable {α : Type*} [DecidableEq α] {F D : Finset (Finset α)}
    {M X A B C Y Z : Finset α} {i x : α}

def dual (F : Finset (Finset α)) (i : α) (M : Finset α) :=
  (bases F i).image (fun A => M \ A)

def StableMask (D : Finset (Finset α)) (B : Finset α) : Prop :=
  ∀ A ∈ D, A ∩ B ∈ D

def mask (D : Finset (Finset α)) (B : Finset α) :=
  D.filter (fun A => A ⊆ B)

def Irred (D : Finset (Finset α)) (A : Finset α) : Prop :=
  A ∈ D ∧ ∃ Y ∈ D, Y ⊂ A ∧ ∀ Z ∈ D, Z ⊂ A → Z ⊆ Y

def Rep (D : Finset (Finset α)) (A : Finset α) (x : α) : Prop :=
  x ∈ A ∧ ∀ Z ∈ D, x ∈ Z → A ⊆ Z

theorem dual_card (cap : ∀ X ∈ without F i, X ⊆ M) :
    #(dual F i M) = #(bases F i) := by
  refine card_image_of_injOn ?_
  intro X hx A ha eq
  change M \ X = M \ A at eq
  have h := cap X (mem_filter.mp hx).1
  have g := cap A (mem_filter.mp ha).1
  ext y
  constructor
  · intro yx
    by_contra ya
    exact (mem_sdiff.mp (eq.symm ▸ (mem_sdiff.mpr ⟨h yx,ya⟩ : y ∈ M \ A))).2 yx
  · intro ya
    by_contra yx
    exact (mem_sdiff.mp (eq ▸ (mem_sdiff.mpr ⟨g ya,yx⟩ : y ∈ M \ X))).2 ya

theorem dual_bottom (hm : M ∈ bases F i) : ∅ ∈ dual F i M :=
  mem_image.mpr ⟨M,hm,by simp⟩

theorem missing_meets (hc : ∀ A ∈ F, ∀ Z ∈ F, A ∪ Z ∈ F)
    (h : X ∈ without F i) (M : Finset α) : StableMask (dual F i M) (M \ X) := by
  intro Y hy
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨X ∪ A,(mem_filter.mp (BasePattern.join hc ha h)).1,?_⟩
  ext z
  simp only [mem_inter,mem_sdiff,mem_union]
  tauto

theorem dual_meets (hc : ∀ A ∈ F, ∀ Z ∈ F, A ∪ Z ∈ F)
    (h : B ∈ dual F i M) : StableMask (dual F i M) B := by
  obtain ⟨X,hx,rfl⟩ := mem_image.mp h
  exact missing_meets hc (mem_filter.mp hx).1 M

lemma mask_mem : A ∈ mask D B ↔ A ∈ D ∧ A ⊆ B := mem_filter

theorem principal (h : StableMask D B) (a : A ∈ D) :
    ∃ Z ∈ D, mask D A ∩ mask D B = mask D Z := by
  refine ⟨A ∩ B,h A a,?_⟩
  ext Y
  simp only [mem_inter,mask_mem,subset_inter_iff]
  tauto

theorem least_member (meets : ∀ A ∈ D, StableMask D A)
    (y : Y ∈ D) (xy : x ∈ Y) : ∃ A ∈ D, Rep D A x := by
  let S := D.filter (fun A => x ∈ A)
  have hs : S.Nonempty := ⟨Y,mem_filter.mpr ⟨y,xy⟩⟩
  obtain ⟨A,a,g⟩ := exists_min_image S card hs
  obtain ⟨ad,xa⟩ := mem_filter.mp a
  refine ⟨A,ad,xa,?_⟩
  intro Z zd xz
  have p : A ∩ Z ∈ S := mem_filter.mpr ⟨meets Z zd A ad,mem_inter.mpr ⟨xa,xz⟩⟩
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (g _ p))

omit [DecidableEq α] in
theorem rep_iff (h : Rep D A x) (z : Z ∈ D) : x ∈ Z ↔ A ⊆ Z :=
  ⟨h.2 Z z,fun sub => sub h.1⟩

theorem rep_count (h : Rep D A x) :
    #{Z ∈ D | x ∈ Z} = #{Z ∈ D | A ⊆ Z} := by
  congr 1
  ext Z
  simp only [mem_filter]
  exact and_congr_right (rep_iff h)

theorem has_rep (meets : ∀ Z ∈ D, StableMask D Z) (h : Irred D A) :
    ∃ x, Rep D A x := by
  obtain ⟨a,Y,y,ya,m⟩ := h
  obtain ⟨x,xa,xy⟩ := exists_of_ssubset ya
  refine ⟨x,xa,?_⟩
  intro Z z xz
  by_contra notsub
  have u : A ∩ Z ⊂ A :=
    Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun e => notsub (inter_eq_left.mp e)⟩
  exact xy (m _ (meets Z z A a) u (mem_inter.mpr ⟨xa,xz⟩))

omit [DecidableEq α] in
theorem rep_unique (a : A ∈ D) (z : Z ∈ D)
    (h : Rep D A x) (g : Rep D Z x) : A = Z :=
  Subset.antisymm (h.2 Z z g.1) (g.2 A a h.1)

theorem rep_reads (a : A ∈ D) (h : Rep D A x) (b : StableMask D B) :
    A ∈ mask D B ↔ x ∈ B := by
  rw [mask_mem]
  refine ⟨fun p => p.2 h.1,fun g => ⟨a,?_⟩⟩
  exact (h.2 _ (b A a) (mem_inter.mpr ⟨h.1,g⟩)).trans inter_subset_right

theorem separate (c : StableMask D C) (bad : ¬mask D B ⊆ mask D C) :
    ∃ A, Irred D A ∧ A ∈ mask D B ∧ A ∉ mask D C := by
  let S := (mask D B).filter (fun A => A ∉ mask D C)
  have hs : S.Nonempty := by
    by_contra e
    apply bad
    intro A a
    by_contra h
    exact e ⟨A,mem_filter.mpr ⟨a,h⟩⟩
  obtain ⟨A,a,g⟩ := exists_min_image S card hs
  obtain ⟨ab,ac⟩ := mem_filter.mp a
  obtain ⟨ad,sub⟩ := mask_mem.mp ab
  have u : A ∩ C ⊂ A := Finset.ssubset_iff_subset_ne.mpr
    ⟨inter_subset_left,fun h => ac (mask_mem.mpr ⟨ad,inter_eq_left.mp h⟩)⟩
  refine ⟨A,⟨ad,A ∩ C,c A ad,u,?_⟩,ab,ac⟩
  intro Z z za
  apply subset_inter za.1
  by_contra h
  have hzc : Z ∉ mask D C := fun p => h (mask_mem.mp p).2
  have hz : Z ∈ S := mem_filter.mpr ⟨mask_mem.mpr ⟨z,za.1.trans sub⟩,hzc⟩
  exact (not_lt_of_ge (g Z hz)) (card_lt_card za)

theorem recover_mask (b : StableMask D B) (c : StableMask D C)
    (agree : ∀ A, Irred D A → (A ∈ mask D B ↔ A ∈ mask D C)) :
    mask D B = mask D C := by
  apply Subset.antisymm
  · by_contra h
    obtain ⟨A,a,hb,hc⟩ := separate c h
    exact hc ((agree A a).mp hb)
  · by_contra h
    obtain ⟨A,a,hc,hb⟩ := separate b h
    exact hb ((agree A a).mpr hc)

theorem agreed (meets : ∀ A ∈ D, StableMask D A)
    (b : StableMask D B) (c : StableMask D C)
    (same : mask D B = mask D C) (hx : ∃ Y ∈ D, x ∈ Y) :
    x ∈ B ↔ x ∈ C := by
  obtain ⟨Y,y,xy⟩ := hx
  obtain ⟨A,a,rep⟩ := least_member meets y xy
  rw [← rep_reads a rep b,← rep_reads a rep c,same]

/-- Use W = all unrestricted coordinates, or only those within a fibre
and keep the exterior fixed. The candidate list may include masks which
never arise from any row. -/
theorem capacity {Q : Finset (Finset α)} {W : Finset α} {L : Finset (Finset (Finset α))}
    (meets : ∀ A ∈ D, StableMask D A)
    (valid : ∀ X ∈ Q, StableMask D (M \ X)) (sub : ∀ X ∈ Q, X ⊆ M)
    (list : ∀ X ∈ Q, mask D (M \ X) ∈ L)
    (fixed : ∀ X ∈ Q, ∀ Y ∈ Q, ∀ x ∈ M, x ∉ W →
      (¬∃ A ∈ D, x ∈ A) → (x ∈ X ↔ x ∈ Y)) :
    #Q ≤ #L * 2^#W := by
  let f := fun X => (mask D (M \ X),X ∩ W)
  have p : Q.image f ⊆ L ×ˢ W.powerset := by
    intro Z hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨list X hx,mem_powerset.mpr inter_subset_right⟩
  have inj : Set.InjOn f ↑Q := by
    intro X hx Y hy e
    have same := congrArg Prod.fst e
    change mask D (M \ X) = mask D (M \ Y) at same
    have w := congrArg Prod.snd e
    change X ∩ W = Y ∩ W at w
    ext x
    by_cases m : x ∈ M
    · by_cases inside : x ∈ W
      · simpa only [mem_inter,inside,and_true] using
          (show x ∈ X ∩ W ↔ x ∈ Y ∩ W by rw [w])
      by_cases seen : ∃ A ∈ D, x ∈ A
      · have h := agreed meets (valid X hx) (valid Y hy) same seen
        simp only [mem_sdiff,m,true_and] at h
        tauto
      exact fixed X hx Y hy x m inside seen
    have x1 : x ∉ X := fun h => m (sub X hx h)
    have y1 : x ∉ Y := fun h => m (sub Y hy h)
    simp [x1,y1]
  simpa only [card_image_of_injOn inj,card_product,card_powerset] using card_le_card p

theorem extend_lower {E : Finset (Finset α)} (h : StableMask E X)
    (a : A ∈ E) : X ∩ A ∈ E := by rw [inter_comm]; exact h A a

theorem charge {e j a : ℤ} (inSet : 1 ≤ j) (low : j ≤ a)
    (unique : j = 1 → 3 ≤ a) :
    1-e+2*(if j = 1 then 3 else j) ≤ 1-e+2*a ∧ 5-e ≤ 1-e+2*a := by
  split <;> omega

end Frankl.TraceMasks
