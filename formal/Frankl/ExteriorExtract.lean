module

public import Frankl.ExteriorProjection

/-!
# Recovering the exact smaller frequency problem from a minimizer
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

def Profile (α : Type*) [DecidableEq α] (n t : ℕ) :=
  ∃ F : CubeFamily α, Joined F ∧ #F=n ∧ ∀ i, degree F i ≤ t

def Outer (e : Fin 4 ↪ α) (k t : ℕ) :=
  ∃ H, Extremal e H k ∧ ∀ i ∈ outside e H, degree H i ≤ t

lemma varies (r : Extremal e H k) (p : part e H Z = cube) (b : choices B) :
    Varies Z (absent e H Z B) (group e H Z B) := by
  refine ⟨(r.layout p).valid B b,?_⟩
  intro X x j h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  by_contra a
  exact v (absent_of_group x (mem_sdiff.mpr ⟨u,a⟩))

theorem extract (r : Extremal e H k) : ∃ U ⊆ outside e H, ∃ F ⊆ U.powerset,
    Joined F ∧ #F = k+2 ∧ ∀ i ∈ U, degree H i = 58 + 45*k + 10*degree F i := by
  obtain ⟨Z,p⟩ := r.full
  let U := absent e H Z wingL
  let A := group e H Z wingL
  have h : Varies Z U A := varies r p (.inr (.inl rfl))
  have a : U ⊆ Z := absent_sub ..
  have n : #A = k+1 := (r.count p).lefts
  have z := tag_card h
  rw [n] at z
  refine ⟨U,by rw [r.actual p];exact a,_,projected_fit U (insert Z A),
    projected_closed (include_top h.toValid) U,z,?_⟩
  intro j u
  have g : holes H j = 4 + 10*holes A j := only_left r p u
  have f := tag_holes h a u
  have b := split H j
  have m := split (project U (insert Z A)) j
  have s := r.size
  omega

theorem from_outer (h : Outer e k (58+45*k+10*t)) : Profile α (k+2) t := by
  obtain ⟨H,r,d⟩ := h
  obtain ⟨U,u,F,f,c,n,a⟩ := extract r
  refine ⟨F,c,n,fun i => ?_⟩
  by_cases j : i ∈ U
  · have v := a i j
    have w := d i (u j)
    omega
  rw [no_degree (fun _ x y => j (mem_powerset.mp (f x) y))]
  exact Nat.zero_le _


end Frankl.Exterior
