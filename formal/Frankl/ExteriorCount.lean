module

public import Frankl.OverlapWitness

/-!
# Counting missing rows for a column outside the two triples
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

def degree (A : CubeFamily α) (i : α) := #(A.filter (i ∈ ·))
def holes (A : CubeFamily α) (i : α) := #(A.filter (i ∉ ·))

lemma split (A : CubeFamily α) (i : α) : degree A i + holes A i = #A :=
  card_filter_add_card_filter_not (s:=A) (fun X => i ∈ X)

lemma no_holes (v : ∀ X ∈ A, i ∈ X) : holes A i = 0 := by
  apply card_eq_zero.mpr
  exact filter_eq_empty_iff.mpr fun X x h => h (v X x)

lemma no_degree (v : ∀ X ∈ A, i ∉ X) : degree A i = 0 := by
  apply card_eq_zero.mpr
  exact filter_eq_empty_iff.mpr v

lemma degree_le (A : CubeFamily α) (i : α) : degree A i ≤ #A :=
  card_le_card (filter_subset ..)

lemma outside_count (v : i ∉ points e) (H : CubeFamily α) :
    (holes H i:ℤ) = ∑ X ∈ tags e H, if i ∉ X then (#(part e H X):ℤ) else 0 := by
  have d := sum_fiberwise_of_maps_to (s := H) (t := tags e H) (g := fun Y => Y \ points e)
    (fun Y y => mem_image_of_mem _ y) (fun Y => if i ∉ Y then (1:ℤ) else 0)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at d
  change _ = (holes H i:ℤ) at d
  rw [← d]
  refine sum_congr rfl fun X _ => ?_
  let R := H.filter (fun Y => Y \ points e = X)
  have h : #(part e H X) = #R := by
    rw [← rename_card e,remap,fibre]
    apply card_image_of_injOn
    intro Y y W w a
    have b := (mem_filter.mp y).2
    have c := (mem_filter.mp w).2
    change Y ∩ points e = W ∩ points e at a
    exact (sdiff_union_inter Y (points e)).symm.trans (by rw [b,← c,a,sdiff_union_inter])
  rw [h]
  have t (Y) (y : Y ∈ R) : i ∈ X ↔ i ∈ Y := by
    rw [← (mem_filter.mp y).2,mem_sdiff]
    simp [v]
  have s : (∑ Y ∈ R, if i ∉ Y then (1:ℤ) else 0) =
      ∑ _ ∈ R, if i ∉ X then (1:ℤ) else 0 :=
    sum_congr rfl fun Y y => by simp only [t Y y]
  rw [s,sum_const,nsmul_eq_mul]
  split <;> simp


end Frankl.Exterior
