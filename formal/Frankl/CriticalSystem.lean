module

public import Frankl.MaxRatio

/-!
# Deletion-minimality at a positive eigenvector
-/

@[expose] public section
namespace Frankl.Critical
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {w : α → ℝ} {r : ℕ}

theorem no_deletion [Infinite α] (v : V.Nonempty) (f : P ⊆ V.powerset) (u : Uniform P r)
    (z : 0 < r) (g : ∀ j ∈ V, 0 < w j) (s : Tight V P r w) (o : Connected V P)
    (h : H ⊂ P) :
    ¬Pass (H.biUnion id) H ∧ ¬FC (H.biUnion id) H := by
  have fit := h.1.trans f
  have sub := support_mono fit
  have a : H ⊆ (H.biUnion id).powerset :=
    fun X x => mem_powerset.mpr fun i hi => mem_biUnion.mpr ⟨X,x,hi⟩
  constructor
  · rintro ⟨q,m,t⟩
    obtain ⟨e,_⟩ := equality_forces_all f u z g s o h.1 a sub (q:=fun j => (q j:ℝ))
      (by exact_mod_cast m) (fun j _ => Nat.cast_nonneg _)
      (fun i hi => by rw [← real_score];exact_mod_cast t _ hi)
    exact h.2 e.ge
  intro c
  have e : FC V H := by
    intro F y t
    obtain ⟨i,hi,k⟩ := c F y t
    exact ⟨i,sub hi,k⟩
  obtain ⟨q,y,t⟩ := (iff_certificate fit v).mp e
  obtain ⟨j,_⟩ := equality_forces_all f u z g s o h.1 fit Subset.rfl
    (q:=q) (by rw [show ∑ i ∈ V, q i = 1 from y.2]; norm_num)
    (fun i _ => y.1.1 i) (necessary_original t)
  exact h.2 j.ge

theorem tight_minimal [Infinite α] (v : V.Nonempty) (f : P ⊆ V.powerset) (u : Uniform P r)
    (z : 0 < r) (g : ∀ j ∈ V, 0 < w j) (s : Tight V P r w) (o : Connected V P)
    (l : SimpleLinks V P) (p : 0 ≤ w) (b : Comparable V w) :
    FC V P ∧ ∀ H ⊂ P, ¬Pass (H.biUnion id) H ∧ ¬FC (H.biUnion id) H :=
  ⟨vector_fc v f u z l p g b (fun i hi => (s i hi).ge),
    fun _ h => no_deletion v f u z g s o h⟩

omit [DecidableEq α] in
lemma adjacent (a : ℝ) (b : 1 ≤ a) (h : ∀ j ∈ V, w j = a ∨ w j = a+1) :
    Comparable V w ∧ ∀ j ∈ V, 0 < w j := by
  constructor
  · intro i hi j hj
    rcases h i hi with e|e <;> rcases h j hj with k|k <;> linarith
  intro j hj
  rcases h j hj with k|k <;> linarith

end Frankl.Critical
