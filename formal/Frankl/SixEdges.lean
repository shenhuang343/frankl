module

public import Frankl.WeakBias

/-!
# Deleting a minimum row after projection

A column deletion identifies exactly the endpoints at the complete bases.
The first unpaired lower row through a chosen point can be deleted too.
For six bases this would produce a weak projection if the deleted row
contained every point of maximum projected degree.
-/
@[expose] public section
namespace Frankl.SixEdges
open Finset LocalWeights WeakBias BasePattern

variable {α : Type*} [DecidableEq α] {F P : Finset (Finset α)}
  {V X Y H A B C M : Finset α} {i y z : α}

def dropCol (F : Finset (Finset α)) (i : α) := F.image (fun X => X.erase i)

def single (F : Finset (Finset α)) (i : α) := without F i \ bases F i

lemma bases_sub (F : Finset (Finset α)) (i : α) : bases F i ⊆ F :=
  fun _ hx => (both.mp hx).1.1

lemma projected (hx : X ∈ without F i) : X ∈ dropCol F i :=
  mem_image.mpr ⟨X,(missing.mp hx).1,erase_eq_of_notMem (missing.mp hx).2⟩

theorem closed (hc : Joined F) (i : α) : Joined (dropCol F i) := by
  intro X hx Y hy
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨C,hc',rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨B ∪ C,hc B hb C hc',erase_union_distrib ..⟩

lemma upper (hx : X ∈ F \ bases F i) (hy : Y ∈ F) (eq : X.erase i = Y.erase i)
    (iy : i ∈ Y) : i ∈ X := by
  by_contra ix
  obtain ⟨xf,out⟩ := mem_sdiff.mp hx
  rw [erase_eq_of_notMem ix] at eq
  exact out (both.mpr ⟨⟨xf,ix⟩,by rwa [eq,insert_erase iy]⟩)

theorem unique_rep (F : Finset (Finset α)) (i : α) :
    Set.InjOn (fun X : Finset α => X.erase i) ↑(F \ bases F i) := by
  intro X hx Y hy eq
  change X.erase i = Y.erase i at eq
  by_cases ix : i ∈ X
  · have iy := upper hy (mem_sdiff.mp hx).1 eq.symm ix
    exact (insert_erase ix).symm.trans ((congrArg (insert i) eq).trans (insert_erase iy))
  have iy := mt (upper hx (mem_sdiff.mp hy).1 eq) ix
  rwa [erase_eq_of_notMem ix,erase_eq_of_notMem iy] at eq

lemma reps (F : Finset (Finset α)) (i : α) : dropCol F i = dropCol (F \ bases F i) i := by
  refine Subset.antisymm ?_ (image_mono _ sdiff_subset)
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  by_cases yp : Y ∈ bases F i
  · obtain ⟨⟨_,iy⟩,up⟩ := both.mp yp
    refine mem_image.mpr ⟨insert i Y,mem_sdiff.mpr ⟨up,?_⟩,erase_insert_eq_erase ..⟩
    exact fun h => (both.mp h).1.2 (mem_insert_self ..)
  exact mem_image.mpr ⟨Y,mem_sdiff.mpr ⟨hy,yp⟩,rfl⟩

theorem count (F : Finset (Finset α)) (i : α) :
    #(dropCol F i) + #(bases F i) = #F := by
  rw [reps,dropCol,card_image_of_injOn (unique_rep F i)]
  exact card_sdiff_add_card_eq_card (bases_sub ..)

theorem loss (F : Finset (Finset α)) (ne : z ≠ i) :
    degree (dropCol F i) z + degree (bases F i) z = degree F z := by
  rw [reps,dropCol,degree,filter_image,card_image_of_injOn
    ((unique_rep F i).mono (coe_subset.mpr (filter_subset _ _)))]
  have eq : {X ∈ F \ bases F i | z ∈ X.erase i} =
      {X ∈ F | z ∈ X} \ {X ∈ bases F i | z ∈ X} := by
    ext X
    simp only [mem_filter,mem_sdiff,mem_erase]
    tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ (bases_sub ..))

lemma under (hc : Joined F) (hh : H ∈ single F i)
    (hx : X ∈ dropCol F i) (sub : X ⊆ H) : X ∈ single F i := by
  obtain ⟨hq,out⟩ := mem_sdiff.mp hh
  obtain ⟨hf,ih⟩ := missing.mp hq
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  have impossible (Z : Finset α) (hz : Z ∈ F) (eq : Z = insert i (Y.erase i)) : False := by
    have h := hc Z hz H hf
    rw [eq,insert_union,union_eq_right.mpr sub] at h
    exact out (both.mpr ⟨⟨hf,ih⟩,h⟩)
  have iy : i ∉ Y := fun h => impossible Y hy (insert_erase h).symm
  exact mem_sdiff.mpr ⟨missing.mpr ⟨by rwa [erase_eq_of_notMem iy],by simp⟩,
    fun h => impossible _ (both.mp h).2 rfl⟩

def First (F : Finset (Finset α)) (i y : α) (H : Finset α) : Prop :=
  H ∈ single F i ∧ y ∈ H ∧ ∀ X ∈ single F i, y ∈ X → #H ≤ #X

theorem choose_first (existsRow : ∃ X ∈ single F i, y ∈ X) : ∃ H, First F i y H := by
  obtain ⟨X,hx,yx⟩ := existsRow
  obtain ⟨H,hh,lo⟩ := exists_min_image {X ∈ single F i | y ∈ X} card
    ⟨X,mem_filter.mpr ⟨hx,yx⟩⟩
  exact ⟨H,(mem_filter.mp hh).1,(mem_filter.mp hh).2,fun Z hz yz => lo Z (mem_filter.mpr ⟨hz,yz⟩)⟩

lemma first_subset (hc : Joined F) (first : First F i y H)
    (hx : X ∈ (dropCol F i).erase H) (sub : X ⊆ H) : y ∉ X := by
  obtain ⟨ne,h⟩ := mem_erase.mp hx
  exact fun yx => ne (eq_of_subset_of_card_le sub (first.2.2 X (under hc first.1 h sub) yx))

theorem remove_first (hc : Joined F) (first : First F i y H) :
    Joined ((dropCol F i).erase H) := by
  intro X hx Y hy
  refine mem_erase.mpr ⟨?_,closed hc i X (mem_erase.mp hx).2 Y (mem_erase.mp hy).2⟩
  intro eq
  have yxy := mem_union.mp (eq.symm ▸ first.2.1 : y ∈ X ∪ Y)
  exact yxy.elim (first_subset hc first hx (eq ▸ subset_union_left))
    (first_subset hc first hy (eq ▸ subset_union_right))

theorem extra_row (first : First F i y H) :
    #((dropCol F i).erase H) + #(bases F i) + 1 = #F := by
  have mem : H ∈ dropCol F i := projected (mem_sdiff.mp first.1).1
  rw [card_erase_of_mem mem]
  have := count F i
  have := card_pos.mpr ⟨H,mem⟩
  omega

theorem extra_loss (first : First F i y H) (ne : z ≠ i) :
    degree ((dropCol F i).erase H) z + degree (bases F i) z +
      (if z ∈ H then 1 else 0) = degree F z := by
  have mem : H ∈ dropCol F i := projected (mem_sdiff.mp first.1).1
  have := loss F ne
  unfold degree at *
  rw [filter_erase]
  split
  · next inz =>
    have h : H ∈ {X ∈ dropCol F i | z ∈ X} := mem_filter.mpr ⟨mem,inz⟩
    rw [card_erase_of_mem h]
    have := card_pos.mpr ⟨H,h⟩
    omega
  · next out =>
    have hh : H ∉ {X ∈ dropCol F i | z ∈ X} := fun h => out (mem_filter.mp h).2
    rw [erase_eq_of_notMem hh]
    omega

/-- Only the conclusion for a weak family with one strict inequality is
needed from the density calculation. -/
def Budget (G : Finset (Finset α)) (V : Finset α) : Prop :=
  (∀ z ∈ V, 2 * degree G z ≤ #G) →
  (∃ z ∈ V, 2 * degree G z < #G) → allowance #G (fun z => #G - 2 * degree G z) V

lemma saturate (ok : Budget P V) (weak : ∀ z ∈ V, 2 * degree P z ≤ #P)
    (ne : V.Nonempty) : allowance (min #P 650) (fun z => #P - 2 * degree P z) V := by
  by_cases strict : ∃ z ∈ V, 2 * degree P z < #P
  · obtain ⟨z,hz,b⟩ := ok weak strict
    exact ⟨z,hz,by omega⟩
  obtain ⟨z,hz⟩ := ne
  refine ⟨z,hz,?_⟩
  rw [sum_eq_zero]
  · omega
  intro x hx
  exact Nat.sub_eq_zero_of_le (not_lt.mp fun h => strict ⟨x,(mem_erase.mp hx).2,h⟩)

theorem odd_impossible {D k : ℕ} (hc : Joined F) (many : 327 ≤ #(without F i))
    (size : #V = 14) (sub : bases F i ⊆ V.powerset) (outside : i ∉ V)
    (large : 653 ≤ #F) (half : #F = 2*D+1) (strict : ∀ z ∈ V, degree F z ≤ D)
    (e : (#(bases F i) = 5 ∧ k = 2) ∨ (#(bases F i) = 7 ∧ k = 3))
    (weak : ∀ z ∈ V, 2 * degree (dropCol F i) z ≤ #(dropCol F i))
    (ok : Budget (dropCol F i) V) : False := by
  have ne : V.Nonempty := card_pos.mp (by omega)
  have b := saturate ok weak ne
  have eq := count F i
  have cap : min #(dropCol F i) 650 = (min #F (650+#(bases F i))) - #(bases F i) := by omega
  rw [cap] at b
  have ranks := odd_ranks hc many (by omega)
  refine odd_projection _ k _ sub ?_ size (by omega) (by omega) b
  intro z hz
  have := loss F (show z ≠ i from fun h => outside (h ▸ hz))
  have := strict z hz
  omega

/-- If one row hits every maximum, all the surviving degrees are at
most half. This records the degree of each survivor before deletion. -/
lemma reduced {D : ℕ} (first : First F i y H) (outside : i ∉ V)
    (half : #F = 2*D+1) (six : #(bases F i) = 6)
    (cap : ∀ z ∈ V, degree (dropCol F i) z + 2 ≤ D)
    (hit : ∀ z ∈ V, degree (dropCol F i) z + 2 = D → z ∈ H) :
    ∀ z ∈ V, 2 * degree ((dropCol F i).erase H) z ≤ #((dropCol F i).erase H) := by
  intro z hz
  have ne : z ≠ i := fun h => outside (h ▸ hz)
  have a := extra_row first
  have b := extra_loss first ne
  have c := loss F ne
  have d := cap z hz
  by_cases has : z ∈ H
  · rw [ite_eq_left has] at b
    omega
  have := mt (hit z hz) has
  rw [ite_eq_right has] at b
  omega

theorem missed_maximum {D : ℕ} (first : First F i y H) (outside : i ∉ V)
    (large : 653 ≤ #F) (half : #F = 2*D+1) (six : #(bases F i) = 6)
    (strict : ∀ z ∈ V, degree F z ≤ D)
    (cap : ∀ z ∈ V, degree (dropCol F i) z + 2 ≤ D)
    (sub : A ⊆ V) (size : 6 ≤ #A) (many : ∀ z ∈ A, 4 ≤ degree (bases F i) z)
    (ok : Budget ((dropCol F i).erase H) V) :
    ∃ z ∈ V, degree (dropCol F i) z + 2 = D ∧ z ∉ H := by
  by_contra! fail
  have weak := reduced first outside half six cap fail
  have ne : V.Nonempty := card_pos.mp (by have := card_le_card sub; omega)
  have b := saturate ok weak ne
  have eq := extra_row first
  have cap' : min #((dropCol F i).erase H) 650 = (min #F 657) - 7 := by omega
  rw [cap'] at b
  refine six_projection _ _ sub ?_ many size (by omega) b
  intro z hz
  have nz : z ≠ i := fun h => outside (h ▸ hz)
  have := extra_loss first nz
  have := strict z hz
  omega

theorem heavy_base (hc : Joined F) (many : 327 ≤ #(without F i))
    (six : #(bases F i) = 6) (ha : A ∈ bases F i) (four : 4 ≤ #(above F i A)) :
    6 ≤ #A ∧ ∀ z ∈ A, 4 ≤ degree (bases F i) z := by
  have le : #(above F i A) ≤ 6 := (card_le_card (filter_subset _ _)).trans six.le
  refine ⟨BasePattern.rank (t := 5) hc ha le (by omega),?_⟩
  intro z hz
  exact four.trans (card_le_card (fun X hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2 hz⟩))

end Frankl.SixEdges
