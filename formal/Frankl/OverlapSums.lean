module

public import Frankl.OverlapSections

/-!
# Adding the local scores on arbitrary outside parts
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ}

lemma active_part : Z ∈ tags e H ↔ (part e H Z).Nonempty := by
  rw [← card_pos,← rename_card e,remap,card_pos]
  simp only [tags,fibre,image_nonempty,filter_nonempty_iff,mem_image]

lemma active_base (s : rename e core ⊆ H) : ∅ ∈ tags e H := by
  have u : ∅ ∈ H := s (by simpa using (mem_relabel (e:=e) (T:=∅) (B:=core)).mpr (by decide))
  exact mem_image.mpr ⟨∅,u,empty_sdiff _⟩

lemma base_in (s : rename e core ⊆ H) : core ⊆ part e H ∅ := by
  intro T t
  rw [← mem_relabel (e:=e),part_empty]
  exact mem_inter.mpr ⟨s (mem_relabel.mpr t),rename_fit e core (mem_relabel.mpr t)⟩

lemma bias_map (e : Fin 4 ↪ α) (B : Cells) (t : Fin 4) :
    bias (rename e B) (e t) = bias B t := by
  have u := rename_mark e B t
  rw [← to_mark] at u
  change (bias (rename e B) (e t) : ℝ) = (bias B t : ℝ) at u
  exact_mod_cast u

lemma bias_sum (e : Fin 4 ↪ α) (H : CubeFamily α) (t : Fin 4) :
    ∑ Z ∈ tags e H, bias (part e H Z) t = bias H (e t) := by
  have a := bias_fibres H (mem_points e t)
  simp_rw [← remap,bias_map] at a
  exact a

lemma size_sum (e : Fin 4 ↪ α) (H : CubeFamily α) :
    ∑ Z ∈ tags e H, (#(part e H Z):ℤ) = #H := by
  have a := fibres_sum H (points e) (fun _ => 1)
  simpa only [tags,sum_const,nsmul_eq_mul,mul_one,← remap,rename_card] using a

def amount (e : Fin 4 ↪ α) (H : CubeFamily α) (f : Cells → ℤ) :=
  ∑ Z ∈ tags e H, f (part e H Z)

lemma centre_sum (e : Fin 4 ↪ α) (H : CubeFamily α) :
    2 * amount e H centre = bias H (e 0) + bias H (e 1) := by
  unfold amount centre
  simp_rw [mul_sum,← charge_pair,sum_add_distrib,bias_sum]

lemma total_sum (e : Fin 4 ↪ α) (H : CubeFamily α) :
    2 * amount e H total = bias H (e 0) + bias H (e 1) + (bias H (e 2) + bias H (e 3)) := by
  unfold amount total centre
  simp_rw [mul_sum,mul_add,← charge_pair,sum_add_distrib,bias_sum]

lemma cost_sum (e : Fin 4 ↪ α) (H : CubeFamily α) :
    amount e H cost = (#H:ℤ) + 7 * amount e H centre + 24 * amount e H total := by
  unfold amount cost
  simp_rw [sum_add_distrib,← mul_sum,size_sum]


end Frankl.TwoTriples
