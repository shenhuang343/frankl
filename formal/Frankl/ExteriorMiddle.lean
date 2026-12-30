module

public import Frankl.ExteriorProduct

/-!
# Building the middle group with controlled frequencies
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

lemma four_profile (e : Fin 4 ↪ α) (c : Joined B) (h : #B=n) (d : ∀ i, degree B i ≤ t) :
    Profile α n t := by
  refine ⟨rename e B,rename_closed _ c,(rename_card ..).trans h,?_⟩
  intro i
  by_cases v : i ∈ points e
  · obtain ⟨j,_,rfl⟩ := mem_map.mp v
    have z := bias_map e B j
    unfold bias at z
    rw [rename_card] at z
    have b := d j
    unfold degree at b ⊢
    omega
  rw [no_degree (A:=rename e B) (i:=i) (fun _ x y => v (mem_powerset.mp (rename_fit e B x) y))]
  exact Nat.zero_le _

lemma profile5 (e : Fin 4 ↪ α) : Profile α 5 3 :=
  four_profile e (B:={∅,{0},{1},spine,univ}) (by unfold LocalWeights.Joined;decide)
    (by decide) (by decide)

lemma profile7 (e : Fin 4 ↪ α) : Profile α 7 4 :=
  four_profile e (B:=middle) (by unfold LocalWeights.Joined;decide) centre_rows.1 (by decide)

def middle_cap (k t : ℕ) := (25*k + 29 + 10*t)/7

theorem middle_profile [Infinite α] (e : Fin 4 ↪ α) (p : Profile α (k+2) t) :
    Profile α (5*k+7) (middle_cap k t) := by
  have a := p.pos (by omega)
  by_cases v : k = 0
  · subst k
    exact (profile7 e).relax (by unfold middle_cap;omega)
  have u := (p.product (profile5 e) (by omega) (by decide)).trim
    (show 5*k+7 ≤ (k+2)*5 by omega)
  obtain ⟨H,c,d,y⟩ := u
  refine ⟨H,c,d,fun i => ?_⟩
  have w := y i
  have z := degree_le H i
  unfold middle_cap
  omega


end Frankl.Exterior
