module

public import Frankl.FourColumnCount

/-!
# A sharp ninefold increase in the number of rows
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


theorem System.bound (h : System C H i j) : 18*2^#C ≤ #H := by
  induction C using Finset.strongInductionOn generalizing H with
  | _ C ih =>
    by_cases g : ∀ U ∈ C, separates H U
    · have f := card_pos.mpr h.has_block
      rcases (show #C = 1 ∨ 2 ≤ #C by omega) with e|e
      · obtain ⟨U,rfl⟩ := card_eq_one.mp (show #C = 1 by omega)
        obtain ⟨a,b,rfl⟩ := h.shape U (mem_singleton_self _)
        rw [card_singleton]
        exact one_auxiliary h
      exact (Split.mk h g).many e
    push Not at g
    obtain ⟨U,u,v⟩ := g
    have b := ih _ (erase_ssubset u) (h.remove u v)
    have d := (h.move u).parts (h.nonempty u) (fun X x => by_contra fun t => v ⟨X,x,t⟩)
    rw [← card_erase_add_one u,pow_succ',d.1]
    omega


end Frankl.SharpRay
