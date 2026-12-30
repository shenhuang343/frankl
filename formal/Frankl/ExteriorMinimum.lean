module

public import Frankl.ExteriorEquivalent

/-!
# The exact outer minimum and unconditional consequences
-/

@[expose] public section
namespace Frankl.Exterior
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {g : Cells → CubeFamily α} {n t : ℕ}

theorem minimum (e : Fin 4 ↪ α) (k : ℕ) [Infinite α] {q : ℕ}
    (z : IsLeast {t | Profile α (k+2) t} q) :
    IsLeast {t | Outer e k t} (58+45*k+10*q) := by
  refine ⟨to_outer e z.1,?_⟩
  have u : Profile α (k+2) q := z.1
  have p := u.pos (by omega)
  have a : Forces α (k+2) q := by
    intro F c n
    by_contra! h
    have w : Profile α (k+2) (q-1) := ⟨F,c,n,fun i => by have := h i;omega⟩
    have b : q ≤ q-1 := z.2 w
    omega
  rintro s ⟨H,r,g⟩
  obtain ⟨i,d,v⟩ := transfer e a p H r
  exact v.trans (g i d)

lemma ordinary_exists [Infinite α] (n : ℕ) : Profile α n n := by
  obtain ⟨S,_,h⟩ := Infinite.exists_superset_card_eq (∅ : Finset α) n (by simp)
  have w := Nat.lt_two_pow_self (n:=n)
  obtain ⟨F,_,c,f⟩ := SmallExtension.copy_count (c:=n) S (by rw [h];omega)
  exact ⟨F,c,f,fun i => (degree_le _ i).trans f.le⟩

theorem minimum_exists [Infinite α] (e : Fin 4 ↪ α) (k : ℕ) :
    ∃ q, IsLeast {t | Profile α (k+2) t} q ∧
      IsLeast {t | Outer e k t} (58+45*k+10*q) := by
  classical
  have y : ∃ t, Profile α (k+2) t := ⟨_,ordinary_exists _⟩
  have z : IsLeast {t | Profile α (k+2) t} (Nat.find y) :=
    ⟨Nat.find_spec y,fun _ h => Nat.find_min' y h⟩
  exact ⟨_,z,minimum e k z⟩

theorem always_high (e : Fin 4 ↪ α) (k : ℕ) :
    ExteriorForces e k (68+45*k) := by
  have a : Forces α (k+2) 1 := fun _ _ n => variation (by omega)
  simpa only [show 58+45*k+10*1 = 68+45*k by omega] using transfer e a (by decide)

theorem outside_majority (r : Extremal e H k) :
    ∃ i ∈ outside e H, #H < 2*degree H i := by
  obtain ⟨i,v,w⟩ := always_high e k H r
  have u := r.size
  exact ⟨i,v,by omega⟩


end Frankl.Exterior
