module

public import Frankl.FourthHarris

/-!
# Counting distinguished elements on successive layers of a subcube
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def withoutCol (A : CubeFamily α) (i : α) := A.filter (i ∉ ·)

lemma col_withoutCol (A : CubeFamily α) (i : α) : #(col A i) + #(withoutCol A i) = #A :=
  card_filter_add_card_filter_not _

def rows (S : Finset α) (A : CubeFamily α) (n : ℕ) :=
  A.filter fun X => #(S ∩ X) = n

lemma rows_total (S : Finset α) (A : CubeFamily α) :
    ∑ n ∈ range (#S+1), #(rows S A n) = #A := by
  have a := sum_fiberwise_of_maps_to (s:=A) (t:=range (#S+1))
    (g:=fun X => #(S ∩ X)) (fun X _ => mem_range.mpr (Nat.lt_succ_of_le
      (card_le_card inter_subset_left))) (fun _ => (1:ℕ))
  simpa [rows] using a

lemma col_rows (S : Finset α) (A : CubeFamily α) (n : ℕ) :
    ∑ i ∈ S, #(col (rows S A n) i) = n*#(rows S A n) := by
  calc
    _ = ∑ i ∈ S, ∑ X ∈ rows S A n, if i ∈ X then 1 else 0 := by
      simp [sum_boole,col]
    _ = ∑ _X ∈ rows S A n, n := by
      rw [sum_comm]
      refine sum_congr rfl fun X x => ?_
      simpa [sum_boole,filter_mem_eq_inter] using (mem_filter.mp x).2
    _ = _ := by simp [mul_comm]

lemma total_col (S : Finset α) (A : CubeFamily α) :
    ∑ i ∈ S, #(col A i) = ∑ n ∈ range (#S+1), n*#(rows S A n) := by
  simp_rw [← col_rows]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have e (n : ℕ) : col (rows S A n) i = rows S (col A i) n := by
    ext
    simp only [col,rows,mem_filter,and_right_comm]
  simp_rw [e]
  exact (rows_total S _).symm

lemma layer_insert (r : Rising S A) (hj : j ∈ S) (n : ℕ) :
    #(withoutCol (rows S A n) j) ≤ #(col (rows S A (n+1)) j) := by
  refine card_le_card_of_injOn (insert j) ?_ ?_
  · intro X x
    obtain ⟨y,w⟩ := mem_filter.mp x
    obtain ⟨z,t⟩ := mem_filter.mp y
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨r _ z _ hj,?_⟩,mem_insert_self ..⟩
    rw [inter_insert_of_mem hj,card_insert_of_notMem (fun h => w (mem_inter.mp h).2),t]
  intro X x Y y h
  have a := congrArg (fun Z : Finset α => Z.erase j) h
  simpa only [erase_insert (mem_filter.mp x).2,erase_insert (mem_filter.mp y).2] using a

lemma layer_step (r : Rising S A) (hi : i ∈ S) (h : ∀ X ∈ A, i ∈ X) (n : ℕ) :
    #S * #(rows S A n) ≤ n * #(rows S A n) + n * #(rows S A (n+1)) := by
  have b : (∑ j ∈ S, #(withoutCol (rows S A n) j)) + #(rows S A (n+1)) ≤
      ∑ j ∈ S, #(col (rows S A (n+1)) j) := by
    have e : col (rows S A (n+1)) i = rows S A (n+1) :=
      filter_eq_self.mpr (fun _ x => h _ (mem_filter.mp x).1)
    have z : withoutCol (rows S A n) i = ∅ :=
      filter_eq_empty_iff.mpr (fun _ x v => v (h _ (mem_filter.mp x).1))
    rw [← sum_erase_add _ _ hi,← sum_erase_add S (fun j => #(col (rows S A (n+1)) j)) hi,
      e,z,card_empty,add_zero]
    exact Nat.add_le_add_right (sum_le_sum (fun _ x =>
      layer_insert r (mem_of_mem_erase x) n)) _
  have t := sum_congr (s₁:=S) rfl (fun j _ => col_withoutCol (rows S A n) j)
  rw [sum_add_distrib,col_rows,sum_const,smul_eq_mul] at t
  rw [col_rows,add_mul,one_mul] at b
  omega


end Frankl.QuarterFC
