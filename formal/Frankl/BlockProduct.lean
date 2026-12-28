module

public import Frankl.MorrisTests

/-!
# Products of families on disjoint sets of marks
-/

@[expose] public section
namespace Frankl.Restricted
open Finset LocalWeights StopEvents Classes SingleFace

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Join one set on each of two disjoint blocks. -/
def box (A B : CubeFamily α) :=
  (A ×ˢ B).image fun z => z.1 ∪ z.2

lemma box_intro (x : X ∈ A) (y : Y ∈ B) : X ∪ Y ∈ box A B :=
  mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨x,y⟩,rfl⟩

lemma box_elim (z : Z ∈ box A B) : ∃ X ∈ A, ∃ Y ∈ B, X ∪ Y = Z := by
  obtain ⟨⟨X,Y⟩,e,rfl⟩ := mem_image.mp z
  exact ⟨_,(mem_product.mp e).1,_,(mem_product.mp e).2,rfl⟩

lemma box_symm (A B : CubeFamily α) : box A B = box B A := by
  suffices t : ∀ H K : CubeFamily α, box H K ⊆ box K H from Subset.antisymm (t A B) (t B A)
  intro H K Z z
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim z
  rw [union_comm]
  exact box_intro y x

lemma box_fit (a : A ⊆ V.powerset) (b : B ⊆ W.powerset) :
    box A B ⊆ (V ∪ W).powerset := by
  intro Z z
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim z
  exact mem_powerset.mpr (union_subset_union (mem_powerset.mp (a x)) (mem_powerset.mp (b y)))

lemma pair_left (d : Disjoint V W) (x : X ⊆ V) (y : Y ⊆ W) :
    (X ∪ Y) ∩ V = X := by
  rw [union_inter_distrib_right,inter_eq_left.mpr x,
    disjoint_iff_inter_eq_empty.mp (d.symm.mono_left y),union_empty]

lemma box_inj (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset) :
    Set.InjOn (fun z : Finset α × Finset α => z.1 ∪ z.2) (↑(A ×ˢ B) : Set _) := by
  rintro ⟨X,Y⟩ p ⟨X',Y'⟩ q h
  have x := mem_powerset.mp (a (mem_product.mp p).1)
  have y := mem_powerset.mp (b (mem_product.mp p).2)
  have u := mem_powerset.mp (a (mem_product.mp q).1)
  have v := mem_powerset.mp (b (mem_product.mp q).2)
  change X ∪ Y = X' ∪ Y' at h
  apply Prod.ext
  · exact (pair_left d x y).symm.trans ((congrArg (· ∩ V) h).trans (pair_left d u v))
  rw [union_comm,union_comm X'] at h
  exact (pair_left d.symm y x).symm.trans ((congrArg (· ∩ W) h).trans (pair_left d.symm v u))

lemma box_card (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset) :
    #(box A B) = #A * #B := by rw [box,card_image_of_injOn (box_inj d a b),card_product]

lemma box_mark (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset)
    (hi : i ∈ V) : mark i (box A B) = #B * mark i A := by
  rw [mark,box,sum_image (box_inj d a b),sum_product,mark,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  calc
    _ = ∑ _Y ∈ B, if i ∈ X then (1:ℝ) else -1 := by
      refine sum_congr rfl fun Y y => ?_
      have u : i ∉ Y := fun h => disjoint_left.mp d hi (mem_powerset.mp (b y) h)
      simp [u]
    _ = _ := by simp

lemma box_score (d : Disjoint V W) (a : A ⊆ V.powerset) (b : B ⊆ W.powerset)
    (q : α → ℝ) : score (V ∪ W) q (box A B) = #B * score V q A + #A * score W q B := by
  rw [score,sum_union d,score,score,mul_sum,mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [box_mark d a b hi,mul_left_comm]
  exact sum_congr rfl fun i hi => by rw [box_symm,box_mark d.symm b a hi,mul_left_comm]

lemma box_closed (a : Joined A) (b : Joined B) : Joined (box A B) := by
  intro Z z U u
  obtain ⟨X,x,Y,y,rfl⟩ := box_elim z
  obtain ⟨S,s,T,t,rfl⟩ := box_elim u
  rw [union_union_union_comm]
  exact box_intro (a _ x _ s) (b _ y _ t)

end Frankl.Restricted
