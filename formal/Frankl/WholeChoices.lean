module

public import Frankl.RaySystem

/-!
# Independent choices of full and empty blocks
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma System.hit (h : System C H i j) (u : U ∈ C) (b : A ⊆ C)
    (v : U ⊆ supportOf A) : U ∈ A := by
  obtain ⟨l,g⟩ := h.nonempty u
  obtain ⟨W,w,t⟩ := support_mem.mp (v g)
  by_cases z : U = W
  · exact z.symm ▸ w
  exact (disjoint_left.mp (h.apart U u W (b w) z) g t).elim

lemma System.same (h : System C H i j) (a : A ⊆ C) (b : B ⊆ C)
    (v : supportOf A = supportOf B) : A = B := by
  exact Subset.antisymm
    (fun _ u => h.hit (a u) b (v ▸ support_in u))
    (fun _ u => h.hit (b u) a (v.symm ▸ support_in u))

lemma System.subtract (h : System C H i j) (a : A ⊆ C) (x : X ∈ H) :
    X \ supportOf A ∈ H := by
  induction A using Finset.induction_on generalizing X with
  | empty => simpa [supportOf] using x
  | @insert W A _ ih =>
    obtain ⟨u,v⟩ := insert_subset_iff.mp a
    rw [support_insert,← sdiff_sdiff_left]
    exact ih v (h.move u X x).2

lemma System.include (h : System C H i j) (a : A ⊆ C) (x : X ∈ H) :
    X ∪ supportOf A ∈ H := by
  induction A using Finset.induction_on generalizing X with
  | empty => simpa [supportOf] using x
  | @insert W A _ ih =>
    obtain ⟨u,v⟩ := insert_subset_iff.mp a
    rw [support_insert,← union_assoc]
    exact ih v (h.move u X x).1

def orbit (C : CubeFamily α) (X : Finset α) : CubeFamily α :=
  C.powerset.image (fun A => X ∪ supportOf A)

lemma in_orbit : Y ∈ orbit C X ↔ ∃ A ⊆ C, X ∪ supportOf A = Y := by
  simp only [orbit,mem_image,mem_powerset]

lemma orbit_off (d : Disjoint X (supportOf C)) (b : A ⊆ C) :
    (X ∪ supportOf A) ∩ supportOf C = supportOf A := by
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp d,
    inter_eq_left.mpr (support_sub b),empty_union]

lemma System.orbit_size (h : System C H i j) (d : Disjoint X (supportOf C)) :
    #(orbit C X) = 2^#C := by
  rw [orbit,card_image_of_injOn,card_powerset]
  intro A a B b g
  have u := mem_powerset.mp a
  have v := mem_powerset.mp b
  change X ∪ supportOf A = X ∪ supportOf B at g
  exact h.same u v ((orbit_off d u).symm.trans (by rw [g,orbit_off d v]))

lemma System.orbit_sub (h : System C H i j) (x : X ∈ H) : orbit C X ⊆ H := by
  intro Y y
  obtain ⟨A,a,rfl⟩ := in_orbit.mp y
  exact h.include a x

lemma System.mixed_many (h : System C H i j) {a b : α}
    (d : Disjoint ({a,b} : Finset α) (supportOf C)) (u : (Mixed H a b).Nonempty) :
    2^#C ≤ #(Mixed H a b) := by
  obtain ⟨X,x⟩ := u
  obtain ⟨f,g,l⟩ := mixed_member.mp x
  have v : a ∉ supportOf C := disjoint_left.mp d (mem_insert_self ..)
  have t : b ∉ supportOf C :=
    disjoint_left.mp d (mem_insert_of_mem (mem_singleton_self b))
  rw [← h.orbit_size (show Disjoint (X \ supportOf C) (supportOf C) from disjoint_sdiff.symm)]
  apply card_le_card
  intro Y y
  obtain ⟨A,s,rfl⟩ := in_orbit.mp y
  exact mixed_member.mpr ⟨h.include s (h.subtract Subset.rfl f),
    mem_union_left _ (mem_sdiff.mpr ⟨g,v⟩),fun k => (mem_union.mp k).elim
      (fun e => l (mem_sdiff.mp e).1) (fun e => t (support_sub s e))⟩



lemma System.two_splits (h : System C H i j) :
    (Mixed H i j).Nonempty ∧ (Mixed H j i).Nonempty := by
  have e := mixed_formula H i j
  rw [h.first,h.second] at e
  have a : (0:ℤ) < 2^#C := by positivity
  have b : (Mixed H i j).Nonempty := card_pos.mp (by omega)
  have t := h.mixed_many h.sep b
  have g : ((2^#C:ℕ):ℤ) ≤ #(Mixed H i j) := by exact_mod_cast t
  rw [Nat.cast_pow,Nat.cast_ofNat] at g
  exact ⟨b,card_pos.mp (by omega)⟩

lemma System.two_base (h : System C H i j) :
    2*2^#C ≤ #(H ∩ (board C i j).powerset) := by
  let T := ({i,j} : Finset α)
  have e : Disjoint (orbit C ∅) (orbit C T) := by
    refine disjoint_left.mpr (fun Y y z => ?_)
    obtain ⟨A,a,rfl⟩ := in_orbit.mp y
    obtain ⟨B,_,w⟩ := in_orbit.mp z
    have x : i ∈ T ∪ supportOf B := mem_union_left _ (mem_insert_self ..)
    rw [w,empty_union] at x
    exact disjoint_left.mp h.sep (mem_insert_self ..) (support_sub a x)
  have inc (U) (g : U ⊆ T) (u : U ∈ H) :
      orbit C U ⊆ H ∩ (board C i j).powerset := by
    intro X x
    refine mem_inter.mpr ⟨h.orbit_sub u x,mem_powerset.mpr ?_⟩
    obtain ⟨A,a,rfl⟩ := in_orbit.mp x
    exact union_subset_union g (support_sub a)
  have t := card_le_card (union_subset (inc _ (empty_subset _) h.empty) (inc T Subset.rfl h.pair))
  rw [card_union_of_disjoint e,h.orbit_size (disjoint_empty_left ..),h.orbit_size h.sep] at t
  omega


end Frankl.SharpRay
