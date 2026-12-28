module

public import Frankl.CubeApprox

/-!
# Short intervals near a cube of complements
-/

@[expose] public section
namespace Frankl.AverageGap
open Finset LocalWeights UnionImage

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {f : Finset α → Finset α}

def shortRows (P : CubeFamily α) (f : Finset α → Finset α) (t : ℕ) :=
  P.filter fun X => #(f X \ X) < t

def stray (P : CubeFamily α) (f : Finset α → Finset α) (V S : Finset α) :=
  P.filter fun X => ¬ V \ f X ⊆ S

def extra (P : CubeFamily α) (f : Finset α → Finset α) (V S : Finset α) :=
  P.filter fun X => V \ f X ⊆ S ∧ S \ X ≠ V \ f X

theorem turned_size (a : Representation P V V f) :
    #(turned V (P.image f)) = #P := by
  unfold turned
  rw [card_image_of_injOn (reverse_inj a.box),card_image_of_injOn a.injective]

theorem stray_le (a : Representation P V V f) (S : Finset α) :
    #(stray P f V S) ≤ #(turned V (P.image f) \ S.powerset) := by
  refine card_le_card_of_injOn (fun X => V \ f X) ?_ ?_
  · intro X x
    obtain ⟨p,b⟩ := mem_filter.mp x
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ p),fun e => b (mem_powerset.mp e)⟩
  intro X x Y y eq
  have xx := (mem_filter.mp x).1
  have yy := (mem_filter.mp y).1
  exact a.injective xx yy (reverse_inj a.box (mem_image_of_mem _ xx) (mem_image_of_mem _ yy) eq)

lemma smaller (a : Representation P V V f) (x : X ∈ P) (y : Y ∈ P)
    (k : V \ f Y ⊆ S \ X) : X ⊆ Y := by
  apply a.inv _ y _ x
  intro i hi
  by_contra no
  exact (mem_sdiff.mp (k (mem_sdiff.mpr ⟨a.under x (a.inc _ x hi),no⟩))).2 hi

lemma projected (a : Representation P V V f) (x : X ∈ P) (g : V \ f X ⊆ S) :
    V \ f X ⊆ S \ X :=
  fun _ u => mem_sdiff.mpr ⟨g u,fun b => (mem_sdiff.mp u).2 (a.inc _ x b)⟩

theorem extra_le (a : Representation P V V f) (S : Finset α) :
    #(extra P f V S) ≤ #(S.powerset \ turned V (P.image f)) := by
  refine card_le_card_of_injOn (fun X => S \ X) ?_ ?_
  · intro X x
    obtain ⟨p,g,r⟩ := mem_filter.mp x
    refine mem_sdiff.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
    intro e
    obtain ⟨Z,z,eq⟩ := mem_image.mp e
    obtain ⟨Y,y,rfl⟩ := mem_image.mp z
    have b := smaller a p y (le_of_eq eq)
    have d := smaller a y p ((projected a p g).trans (by
      intro i u
      have m : i ∈ V \ f Y := eq.symm ▸ u
      exact projected a y ((le_of_eq eq).trans sdiff_subset) m))
    rw [Subset.antisymm d b] at eq
    exact r eq.symm
  intro X x Y y eq
  obtain ⟨p,g,_⟩ := mem_filter.mp x
  obtain ⟨q,l,_⟩ := mem_filter.mp y
  exact Subset.antisymm (smaller a p q ((projected a q l).trans (le_of_eq eq.symm)))
    (smaller a q p ((projected a p g).trans (le_of_eq eq)))


lemma short_of_equal (a : Representation P V V f) (x : X ∈ P) (s : ¬ X ⊆ S)
    (e : S \ X = V \ f X) : #(f X \ X) < #(V \ S) := by
  apply card_lt_card
  constructor
  · intro i u
    obtain ⟨p,q⟩ := mem_sdiff.mp u
    refine mem_sdiff.mpr ⟨a.under x p,fun t => ?_⟩
    have w : i ∈ S \ X := mem_sdiff.mpr ⟨t,q⟩
    rw [e] at w
    exact (mem_sdiff.mp w).2 p
  intro rev
  apply s
  intro i u
  by_contra t
  exact (mem_sdiff.mp (rev (mem_sdiff.mpr ⟨a.under x (a.inc _ x u),t⟩))).2 u

theorem four_parts (a : Representation P V V f) (S : Finset α) :
    #P ≤ #(turned V (P.image f) \ S.powerset) + #(P ∩ S.powerset) +
      #(S.powerset \ turned V (P.image f)) + #(shortRows P f #(V \ S)) := by
  have sub : P ⊆ stray P f V S ∪ (P ∩ S.powerset) ∪ extra P f V S ∪
      shortRows P f #(V \ S) := by
    intro X x
    simp only [mem_union,stray,extra,shortRows,mem_filter,mem_inter,mem_powerset,x,true_and]
    by_cases h : V \ f X ⊆ S
    · by_cases s : X ⊆ S
      · exact .inl (.inl (.inr s))
      by_cases g : S \ X = V \ f X
      · exact .inr (short_of_equal a x s g)
      exact .inl (.inr ⟨h,g⟩)
    exact .inl (.inl (.inl h))
  have b := (card_le_card sub).trans (card_union_le _ _)
  have c := card_union_le (stray P f V S ∪ (P ∩ S.powerset)) (extra P f V S)
  have d := card_union_le (stray P f V S) (P ∩ S.powerset)
  have l := stray_le a S
  have g := extra_le a S
  omega

theorem short_bound (a : Representation P V V f) (s : Sparse P) (v : 2 ≤ #S) :
    2 * 2^#S ≤ 6 * #(S.powerset \ turned V (P.image f)) + 3 * #(shortRows P f #(V \ S)) := by
  have d := four_parts a S
  have b := card_sdiff_add_card_inter (turned V (P.image f)) S.powerset
  have c := card_sdiff_add_card_inter S.powerset (turned V (P.image f))
  rw [turned_size a] at b
  rw [inter_comm,card_powerset] at c
  have u := s S v
  omega

end Frankl.AverageGap
