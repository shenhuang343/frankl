module

public import Frankl.Pairing

/-!
# Restoring all but one additional coordinate

Fix an upper closure Z, an incoming coordinate i and a source X.
For q outside X and different from i there are two alternatives.
Removing i and q from Z gives another source, or the generators
obtained by restoring all the extra points except q count against
the same capacity as restoring every point.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {A : CubeFamily α}
variable {X Y Z y : Finset α} {i q : α}

def rootRow (A : CubeFamily α) (Z : Finset α) (i : α) :=
  if Z.erase i ∈ A then Z.erase i else Z

def leaves (A : CubeFamily α) (i : α) (X Z : Finset α) :=
  (extra i X Z).filter fun q => (Z.erase i).erase q ∈ A

def gaps (A : CubeFamily α) (i : α) (X Z : Finset α) :=
  (extra i X Z).filter fun q => (Z.erase i).erase q ∉ A

def oneStep (A : CubeFamily α) (Z : Finset α) (i : α) :=
  (arrows A Z i).filter fun X => #(extra i X Z) = 1

theorem root_capacity (A : CubeFamily α) (Z : Finset α) (i : α) :
    #(holes A (rootRow A Z i) i) =
    if Z.erase i ∈ A then #(gens A (Z.erase i)) else #(holes A Z i) := by
  unfold rootRow
  split
  · have eq : holes A (Z.erase i) i = gens A (Z.erase i) := by
      apply filter_true_of_mem
      exact fun _ h a => notMem_erase i Z ((mem_gens.mp h).1 a)
    rw [eq]
  · rfl

theorem holes_empty_of_direct (r : Z.erase i ∈ A) :
    #(holes A Z i) = 0 ∨ i ∉ Z := by
  by_cases hi : i ∈ Z
  · left
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨mem,miss⟩ := mem_filter.mp hy
    obtain ⟨sub,c⟩ := mem_gens.mp mem
    exact notMem_erase i Z (c _ r (subset_erase.mpr ⟨sub,miss⟩) hi)
  · exact Or.inr hi

private theorem arrow_inc (a : X ∈ arrows A Z i) : X ⊆ Z.erase i := by
  obtain ⟨_,e,f⟩ := mem_arrows.mp a
  exact subset_erase.mpr ⟨(insert_subset_iff.mp (mem_gens.mp f).1).2, e⟩

private theorem ext_sep (p : q ∈ extra i X Z) :
    q ∈ Z.erase i ∧ q ∉ X := by
  obtain ⟨a,b⟩ := mem_sdiff.mp p
  exact ⟨mem_erase.mpr ⟨fun e => b (mem_insert.mpr (Or.inl e)),a⟩,
    fun h => b (mem_insert_of_mem h)⟩

theorem restore_one (a : X ∈ arrows A Z i) (v : q ∈ leaves A i X Z) :
    (Z.erase i).erase q ∈ oneStep A Z i ∧
    #(gens A X) ≤ #(gens A ((Z.erase i).erase q)) := by
  obtain ⟨p,r⟩ := mem_filter.mp v
  obtain ⟨sub,n⟩ := ext_sep p
  have e : X ⊆ (Z.erase i).erase q := subset_erase.mpr ⟨arrow_inc a,n⟩
  refine ⟨mem_filter.mpr ⟨mem_arrows.mpr ⟨r,?_,?_⟩,?_⟩, gen_mono A e⟩
  · exact fun h => notMem_erase i Z (mem_of_mem_erase h)
  · obtain ⟨t,cl⟩ := mem_gens.mp (mem_arrows.mp a).2.2
    exact mem_gens.mpr ⟨insert_subset_iff.mpr ⟨(insert_subset_iff.mp t).1,
      (erase_subset _ _).trans (erase_subset _ _)⟩,
      fun W hw w => cl W hw ((insert_subset_insert i e).trans w)⟩
  · have eq : extra i ((Z.erase i).erase q) Z = {q} := by
      have qz := mem_of_mem_erase sub
      have qi := ne_of_mem_erase sub
      ext k
      simp only [extra, mem_sdiff,mem_insert,mem_erase,mem_singleton]
      by_cases x : k=q
      · subst k; tauto
      · tauto
    rw [eq,card_singleton]

theorem oneStep_size (a : X ∈ arrows A Z i) :
    #(leaves A i X Z) * #(gens A X) ≤ ∑ Y ∈ oneStep A Z i, #(gens A Y) := by
  let f (q : α) := (Z.erase i).erase q
  have inj : Set.InjOn f (↑(leaves A i X Z) : Set α) := by
    intro q hq r hr e
    have u := (ext_sep (mem_filter.mp hq).1).1
    by_contra ne
    have elem : q ∈ f r := mem_erase.mpr ⟨ne,u⟩
    rw [← e] at elem
    exact notMem_erase _ _ elem
  have sub : (leaves A i X Z).image f ⊆ oneStep A Z i := by
    intro Y hy
    obtain ⟨q,w,rfl⟩ := mem_image.mp hy
    exact (restore_one a w).1
  calc
    _ = ∑ _ ∈ leaves A i X Z, #(gens A X) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ q ∈ leaves A i X Z, #(gens A (f q)) := sum_le_sum fun _ hq => (restore_one a hq).2
    _ = ∑ Y ∈ (leaves A i X Z).image f, #(gens A Y) := by rw [sum_image inj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _


private theorem force_root (h : Closed A) (hz : Z ∈ A) (a : X ∈ arrows A Z i)
    (g : y ∈ gens A X) {D : Finset α}
    (cases : D = ∅ ∨ ∃ q ∈ gaps A i X Z, D = {q}) :
    y ∪ (extra i X Z \ D) ∈ holes A (rootRow A Z i) i := by
  have lo := arrow_inc a
  obtain ⟨_,ex,cap⟩ := mem_arrows.mp a
  obtain ⟨yx,force⟩ := mem_gens.mp g
  have small : y ∪ (extra i X Z \ D) ⊆ Z.erase i :=
    union_subset (yx.trans lo) fun _ he => (ext_sep (mem_sdiff.mp he).1).1
  refine mem_filter.mpr ⟨mem_gens.mpr ⟨?_,?_⟩,fun m => notMem_erase _ _ (small m)⟩
  · unfold rootRow
    split
    · exact small
    · exact small.trans (erase_subset _ _)
  intro W hw w
  have xw := force W hw (subset_union_left.trans w)
  by_cases iw : i ∈ W
  · have zw := (mem_gens.mp cap).2 W hw (insert_subset_iff.mpr ⟨iw,xw⟩)
    unfold rootRow
    split
    · exact (erase_subset _ _).trans zw
    · exact zw
  have all (j) (hj : j ∈ Z.erase i) (miss : j ∉ W) : j ∈ D := by
    have extra' : j ∈ extra i X Z := mem_sdiff.mpr ⟨mem_of_mem_erase hj, fun v =>
      (mem_insert.mp v).elim (ne_of_mem_erase hj) (fun m => miss (xw m))⟩
    by_contra n
    exact miss (w (mem_union_right _ (mem_sdiff.mpr ⟨extra',n⟩)))
  have tw : Z.erase i ⊆ W := by
    intro j hj
    by_contra miss
    have jd := all j hj miss
    rcases cases with eq | ⟨q,hq,eq⟩
    · rw [eq] at jd; exact notMem_empty _ jd
    have je : j=q := mem_singleton.mp (eq ▸ jd)
    subst j
    apply (mem_filter.mp hq).2
    have e : (Z.erase i).erase q = Z ∩ W := by
      apply Subset.antisymm
      · intro u hu
        obtain ⟨ne,us⟩ := mem_erase.mp hu
        refine mem_inter.mpr ⟨mem_of_mem_erase us,?_⟩
        by_contra m
        exact ne (mem_singleton.mp (show u ∈ ({q} : Finset α) by rw [← eq];exact all u us m))
      · intro u hu
        obtain ⟨uz,uw⟩ := mem_inter.mp hu
        exact mem_erase.mpr ⟨fun e => miss (e ▸ uw),mem_erase.mpr ⟨fun e => iw (e ▸ uw),uz⟩⟩
    rw [e]
    exact h Z hz W hw
  have tt : Z.erase i = Z ∩ W := Subset.antisymm (subset_inter (erase_subset _ _) tw)
    (subset_erase.mpr ⟨inter_subset_left, fun w => iw (mem_inter.mp w).2⟩)
  have here : Z.erase i ∈ A := tt.symm ▸ h Z hz W hw
  rwa [rootRow,ite_eq_left here]

theorem gap_capacity (h : Closed A) (hz : Z ∈ A) (a : X ∈ arrows A Z i) :
    (#(gaps A i X Z)+1) * #(gens A X) ≤ #(holes A (rootRow A Z i) i) := by
  let f (q : α) := ({q} : Finset α)
  let U := insert ∅ ((gaps A i X Z).image f)
  let C := U ×ˢ (gens A X)
  let push (p : Finset α × Finset α) := p.2 ∪ (extra i X Z \ p.1)
  have alt (D) (hd : D ∈ U) : D = ∅ ∨ ∃ q ∈ gaps A i X Z, D = {q} := by
    rcases mem_insert.mp hd with r|r
    · exact Or.inl r
    obtain ⟨q,hq,rfl⟩ := mem_image.mp r
    exact Or.inr ⟨q,hq,rfl⟩
  have sub (D) (hd : D ∈ U) : D ⊆ extra i X Z := by
    rcases alt D hd with rfl|⟨q,hq,rfl⟩
    · exact empty_subset _
    · exact singleton_subset_iff.mpr (mem_filter.mp hq).1
  have undo (p) (hp : p ∈ C) : extra i X Z \ push p = p.1 ∧ push p ∩ X = p.2 := by
    obtain ⟨w,g⟩ := mem_product.mp hp
    have t := sub _ w
    have v := (mem_gens.mp g).1
    constructor <;> ext j <;> simp only [mem_sdiff,mem_inter,mem_union,push] <;>
      have s : j ∈ p.1 → j ∈ extra i X Z := fun r => t r
    all_goals
      have d : j ∈ p.2 → j ∈ X := fun r => v r
      have n : j ∈ extra i X Z → j ∉ X := fun r => (ext_sep r).2
      tauto
  have inj : Set.InjOn push (↑C : Set (Finset α × Finset α)) := by
    intro p hp q hq e
    have w := undo p hp
    rw [e] at w
    exact Prod.ext (w.1.symm.trans (undo q hq).1) (w.2.symm.trans (undo q hq).2)
  have inc : C.image push ⊆ holes A (rootRow A Z i) i := by
    intro z hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨w,g⟩ := mem_product.mp hp
    exact force_root h hz a g (alt _ w)
  have ucard : #U = #(gaps A i X Z)+1 := by
    have miss : (∅ : Finset α) ∉ (gaps A i X Z).image f := by simp [f]
    have fi : Function.Injective f := fun _ _ e => singleton_injective e
    rw [show U = _ from rfl,card_insert_of_notMem miss,card_image_of_injective _ fi]
  have bound := card_le_card inc
  rwa [card_image_of_injOn inj,show #C = _ from card_product _ _,ucard] at bound


/-- All groups with exactly one extra coordinate have total size at least
this integer multiple of the size of any chosen incoming group. -/
theorem oneStep_bound (h : Closed A) (hz : Z ∈ A) (a : X ∈ arrows A Z i) :
    (#(extra i X Z)+1-#(holes A (rootRow A Z i) i)/#(gens A X)) * #(gens A X) ≤
      ∑ Y ∈ oneStep A Z i, #(gens A Y) := by
  have decomp : #(leaves A i X Z) + #(gaps A i X Z) = #(extra i X Z) :=
    card_filter_add_card_filter_not ..
  have cp := (Nat.le_div_iff_mul_le (gen_pos A X)).mpr (gap_capacity h hz a)
  exact (Nat.mul_le_mul_right _ (show #(extra i X Z)+1-
    #(holes A (rootRow A Z i) i)/#(gens A X) ≤ #(leaves A i X Z) by omega)).trans
      (oneStep_size a)

/-- The full size of each group is at most the direct size, or the number
of lower generators of Z if there is no direct row. -/
theorem root_bound (h : Closed A) (hz : Z ∈ A) (a : X ∈ arrows A Z i) :
    #(gens A X) ≤ #(holes A (rootRow A Z i) i) := by
  have w := gap_capacity h hz a
  rw [Nat.succ_mul] at w
  omega

end Frankl
