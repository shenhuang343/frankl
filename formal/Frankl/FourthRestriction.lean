module

public import Frankl.FourthSmallSets

/-!
# Loss estimates after a further deletion
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {F : α → CubeFamily α} {D : CubeFamily α}

lemma without_le (r : Rising V P) (hj : j ∈ V) :
    #(withoutCol P j) ≤ #(col P j) := by
  refine card_le_card_of_injOn (insert j) ?_ ?_
  · intro X x
    exact mem_filter.mpr ⟨r _ (mem_filter.mp x).1 _ hj,mem_insert_self ..⟩
  intro X x Y y h
  have a := congrArg (fun Z : Finset α => Z.erase j) h
  simpa only [erase_insert (mem_filter.mp x).2,erase_insert (mem_filter.mp y).2] using a

lemma twice_without (r : Rising V P) (hj : j ∈ V) :
    2 * #(withoutCol P j) ≤ #P := by
  have := without_le r hj
  have := col_withoutCol P j
  omega

lemma outside_without (A D : CubeFamily α) (j : α) :
    #(withoutCol A j) ≤ #(A \ D) + #(withoutCol D j) := by
  have r : withoutCol A j ⊆ (A \ D) ∪ withoutCol D j := by
    intro X x
    obtain ⟨a,b⟩ := mem_filter.mp x
    by_cases d : X ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨d,b⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨a,d⟩)
  exact (card_le_card r).trans (card_union_le ..)

def restAt (F : α → CubeFamily α) (j : α) (i : α) := withoutCol (F i) j

lemma Envelope.rest (p : Envelope V A F) (j : α) :
    Envelope (V.erase j) (withoutCol A j) (restAt F j) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi X x k hk
    obtain ⟨v,w⟩ := mem_filter.mp x
    exact mem_filter.mpr ⟨p.inc i (mem_of_mem_erase hi) _ v _ (mem_of_mem_erase hk),
      fun h => (mem_insert.mp h).elim (fun t => (mem_erase.mp hk).1 t.symm) w⟩
  · intro i hi X x
    exact p.atCol i (mem_of_mem_erase hi) _ (mem_filter.mp x).1
  intro i hi X x
  obtain ⟨u,t⟩ := mem_filter.mp x
  obtain ⟨v,w⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨p.sub i (mem_of_mem_erase hi) (mem_filter.mpr ⟨v,t⟩),w⟩

lemma loss_twice (p : Envelope V A F) (hj : j ∈ V) :
    (#A:ℝ) + loss A F j ≤ 2 * #(withoutCol A j) := by
  have r : (#(col A j):ℝ) ≤ #(F j) := by exact_mod_cast card_le_card (p.sub j hj)
  have w : (#(col A j):ℝ) + #(withoutCol A j) = #A := by exact_mod_cast col_withoutCol A j
  unfold loss
  linarith only [r,w]

lemma reduced_rest (p : Envelope V A F) (hj : j ∈ V) (hi : i ∈ V.erase j)
    (D : CubeFamily α) :
    reduced A F D i ≤ #(withoutCol D j) - loss A F j +
      2 * loss (withoutCol A j) (restAt F j) i := by
  have q : (#(col (withoutCol A j) i):ℝ) ≤ #(col A i) := by
    norm_cast
    exact card_le_card (filter_subset_filter _ (filter_subset ..))
  have d : (2:ℝ) * #(restAt F j i) ≤ #(F i) := by
    exact_mod_cast twice_without (p.inc i (mem_of_mem_erase hi)) hj
  have a : (#(restAt F j i):ℝ) ≤ #(F i \ D) + (#(withoutCol D j):ℝ) := by
    exact_mod_cast outside_without (F i) D j
  have w : (#(col (withoutCol A j) i):ℝ) ≤ #(restAt F j i) := by
    exact_mod_cast card_le_card ((p.rest j).sub i hi)
  have b := loss_twice p hj
  unfold reduced loss
  unfold loss at b
  linarith only [q,d,a,w,b]



theorem restricted_bound (p : Envelope V A F) (hj : j ∈ V) (w : S ⊆ V.erase j)
    (lo : 1 ≤ #S) (hi : #S ≤ 4) {a t : ℝ} (v : t ≤ loss A F j)
    (z : (2:ℝ)^#S * #(rows S (withoutCol A j) 0) ≤ a/2) (D : CubeFamily α) :
    ((2:ℝ)^#S-1) * (∑ i ∈ S, (reduced A F D i - ((#(withoutCol D j):ℝ)-t))) ≤
      #S * (a - #A - t) := by
  have u := loss_bound ((p.rest j).restrict w) lo hi z
  have r := loss_twice p hj
  have n : 0 ≤ (2:ℝ)^#S-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have d : (∑ i ∈ S, (reduced A F D i - ((#(withoutCol D j):ℝ)-t))) ≤
      2 * ∑ i ∈ S, loss (withoutCol A j) (restAt F j) i := by
    rw [mul_sum]
    refine sum_le_sum fun i x => ?_
    linarith only [v,reduced_rest p hj (w x) D]
  apply le_trans (mul_le_mul_of_nonneg_left d n)
  linarith only [u,mul_le_mul_of_nonneg_left (show (#A:ℝ)+t ≤ 2*#(withoutCol A j)
    by linarith only [r,v]) (Nat.cast_nonneg (α:=ℝ) #S)]


end Frankl.QuarterFC
