module

public import Frankl.PairProducts

/-!
# Adding the differences over all external traces
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r k x y : ℕ}

def Multiple (k r x : ℕ) := ∃ t : ℕ, Coins r t ∧ x = k*t

lemma Multiple.zero (k r : ℕ) : Multiple k r 0 := ⟨0,.zero,by simp⟩

lemma Multiple.add (a : Multiple k r x) (b : Multiple k r y) : Multiple k r (x+y) := by
  obtain ⟨m,u,rfl⟩ := a
  obtain ⟨n,v,rfl⟩ := b
  exact ⟨_,u.add v,(mul_add ..).symm⟩

lemma Multiple.total {β : Type*} {f : β → ℕ} (D : Finset β) (e : ∀ i ∈ D, Multiple k r (f i)) :
    Multiple k r (∑ i ∈ D, f i) := by
  classical
  induction D using Finset.induction_on with
  | empty => rw [sum_empty];exact .zero ..
  | @insert i D u ih =>
    rw [sum_insert u]
    exact (e i (mem_insert_self ..)).add (ih fun _ h => e _ (mem_insert_of_mem h))

lemma internal_difference (h : Eligible V P) (a : Toggle P U A) (b : Toggle P U B)
    (f : A ⊆ B) (g : B ⊆ U.powerset) (p : Paired P U) (v : free V P ⊆ U)
    (u : U ⊆ covered P) :
    Multiple (2^#(free V P)) (#(U \ free V P)/2-1) (#B-#A) := by
  have s := p.remove (free_paired h.criterion.1 V)
  have w := nested_products h (a.restrict sdiff_subset s) (b.restrict sdiff_subset s)
    (inter_subset_inter f Subset.rfl) inter_subset_right s (sdiff_subset_sdiff u Subset.rfl)
  exact ⟨_,w.2,by rw [remove_free h a p v u (f.trans g),remove_free h b p v u g,Nat.mul_sub]⟩

lemma sections_sub (f : A ⊆ B) : fibre A U Z ⊆ fibre B U Z := by
  intro X x
  obtain ⟨Y,y,e,t⟩ := mem_fibre.mp x
  exact mem_fibre.mpr ⟨Y,f y,e,t⟩

lemma sections_card (f : A ⊆ B) (U : Finset α) :
    ∑ Z ∈ B.image (· \ U), #(fibre A U Z) = #A := by
  have split := sum_fiberwise_of_maps_to
    (s:=A) (t:=B.image (· \ U)) (g:=fun x => x \ U)
    (fun x hx => mem_image_of_mem _ (f hx)) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at split
  refine Eq.trans (sum_congr rfl (fun Z _ => ?_)) split
  apply card_image_of_injOn
  intro X x Y y e
  change X ∩ U = Y ∩ U at e
  exact (sdiff_union_inter X U).symm.trans (by
    rw [e,(mem_filter.mp x).2,← (mem_filter.mp y).2,sdiff_union_inter])

theorem count_difference (h : Eligible V P) (a : Toggle P U A) (b : Toggle P U B)
    (f : A ⊆ B) (p : Paired P U) (v : free V P ⊆ U) (u : U ⊆ covered P) :
    Multiple (2^#(free V P)) (#(U \ free V P)/2-1) (#B-#A) := by
  let D := B.image (· \ U)
  have m (Z : Finset α) := internal_difference h (a.section p Z) (b.section p Z)
    (sections_sub f) fibre_internal p v u
  have x := Multiple.total D (f:=fun Z => #(fibre B U Z) - #(fibre A U Z)) (fun Z _ => m Z)
  rw [sum_tsub_distrib D (fun Z _ => card_le_card (sections_sub (U:=U) (Z:=Z) f)),
    show ∑ Z ∈ D, #(fibre B U Z) = #B from sections_card Subset.rfl U,
    show ∑ Z ∈ D, #(fibre A U Z) = #A from sections_card f U] at x
  exact x


end Frankl.UniversalFC
