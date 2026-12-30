module

public import Frankl.ExteriorBuild

/-!
# An exact degree reduction and a size-by-size equivalence to Frankl
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

theorem profile_iff [Infinite α] (e : Fin 4 ↪ α) (k t : ℕ) :
    Profile α (k+2) t ↔ Outer e k (58 + 45*k + 10*t) :=
  ⟨to_outer e,from_outer⟩

def Forces (α : Type*) [DecidableEq α] (n t : ℕ) :=
  ∀ H : CubeFamily α, Joined H → #H=n → ∃ i, t ≤ degree H i

def ExteriorForces (e : Fin 4 ↪ α) (k t : ℕ) :=
  ∀ H, Extremal e H k → ∃ i ∈ outside e H, t ≤ degree H i

lemma transfer (e : Fin 4 ↪ α) (h : Forces α (k+2) t) (v : 0 < t) :
    ExteriorForces e k (58 + 45*k + 10*t) := by
  intro H r
  obtain ⟨U,u,F,f,c,n,a⟩ := extract r
  obtain ⟨i,d⟩ := h F c n
  have b : i ∈ U := by
    by_contra j
    have w := no_degree (i:=i) (A:=F) (fun _ x y => j (mem_powerset.mp (f x) y))
    omega
  exact ⟨i,u b,by rw [a i b];omega⟩

theorem forces_iff [Infinite α] (e : Fin 4 ↪ α) (k : ℕ) (v : 0 < t) :
    Forces α (k+2) t ↔ ExteriorForces e k (58 + 45*k + 10*t) := by
  refine ⟨fun h => transfer e h v,?_⟩
  intro x F c n
  by_contra! d
  have a : Profile α (k+2) (t-1) := ⟨F,c,n,fun i => by have := d i;omega⟩
  obtain ⟨H,r,b⟩ := to_outer e a
  obtain ⟨i,o,h⟩ := x H r
  have w := b i o
  omega

def FranklAt (α : Type*) [DecidableEq α] (n : ℕ) :=
  ∀ F : CubeFamily α, Joined F → #F=n → ∃ i, n ≤ 2*degree F i

theorem frankl_iff [Infinite α] (e : Fin 4 ↪ α) (k : ℕ) :
    FranklAt α (k+2) ↔ ExteriorForces e k (68 + 50*k) := by
  constructor
  · intro h H r
    have a : Forces α (k+2) ((k+3)/2) := by
      intro F c n
      obtain ⟨i,y⟩ := h F c n
      exact ⟨i,by omega⟩
    obtain ⟨i,u,b⟩ := transfer e a (by omega) H r
    exact ⟨i,u,by omega⟩
  intro h F c n
  by_contra! d
  have a : Profile α (k+2) ((k+1)/2) := ⟨F,c,n,fun i => by have := d i;omega⟩
  obtain ⟨H,r,b⟩ := to_outer e a
  obtain ⟨i,o,y⟩ := h H r
  have w := b i o
  omega

theorem frankl_all [Infinite α] (e : Fin 4 ↪ α) :
    (∀ F : CubeFamily α, Joined F → 2 ≤ #F → ∃ i, #F ≤ 2*degree F i) ↔
    ∀ k, ExteriorForces e k (68 + 50*k) := by
  constructor
  · intro h k
    refine (frankl_iff e k).mp fun F c s => ?_
    rw [← s]
    exact h F c (by omega)
  intro h F c v
  have w := (frankl_iff e (#F-2)).mpr (h _)
  obtain ⟨i,u⟩ := w F c (by omega)
  exact ⟨i,by omega⟩


end Frankl.Exterior
