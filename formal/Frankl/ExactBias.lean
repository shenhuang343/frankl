module

public import Frankl.ParitySteps

/-!
# Prescribing the signed excess over half on every marked column
-/

@[expose] public section
namespace Frankl.SignedFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces AtomFC Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {z : α → ℤ}

def Attains (V : Finset α) (P : CubeFamily α) (z : α → ℤ) :=
  ∃ H, Joined H ∧ H ∩ V.powerset = P ∧ ∀ i ∈ V, bias H i = z i

lemma realise (p : P ⊆ V.powerset) (c : Joined P)
    (a : Adds V P (fun i => z i - bias P i)) : Attains V P z := by
  obtain ⟨F,t,e,w⟩ := a P c (inter_eq_left.mpr p)
  exact ⟨F,t,e,fun i hi => by rw [w i hi,add_sub_cancel]⟩

lemma Attains.parity (a : Attains V P z) : SameParity V z := by
  obtain ⟨H,_,_,g⟩ := a
  obtain ⟨k,u,e⟩ := SignedFC.parity V H
  exact ⟨k,u,fun i hi => (g i hi).symm.trans (e i hi)⟩

/-- Incompleteness removes every obstruction except the unavoidable common parity. -/
theorem exact_bias [Infinite α] (p : P ⊆ V.powerset) (c : Joined P) (d : ¬ FC V P) :
    Attains V P z ↔ SameParity V z :=
  ⟨Attains.parity,fun a => realise p c (any_increment p d (a.sub (parity V P)))⟩

theorem near_half [Infinite α] (p : P ⊆ V.powerset) (c : Joined P) :
    ¬ FC V P ↔ ∃ H, Joined H ∧ H ∩ V.powerset = P ∧
      ∀ i ∈ V, 2*#(H.filter (i ∈ ·)) + 1 = #H := by
  constructor
  · intro d
    have t : SameParity V (fun _ => -1) := ⟨-1,fun _ => 0,by simp⟩
    obtain ⟨H,h,k,w⟩ := (exact_bias p c d).mpr t
    refine ⟨H,h,k,fun i hi => ?_⟩
    have b : bias H i = -1 := w i hi
    unfold bias at b
    omega
  rintro ⟨H,h,k,w⟩ f
  obtain ⟨i,hi,b⟩ := f _ h (k ▸ inter_subset_left)
  have := w i hi
  omega

theorem all_iff [Infinite α] (p : P ⊆ V.powerset) (c : Joined P) :
    (∀ y, Attains V P y ↔ SameParity V y) ↔ ¬ FC V P := by
  refine ⟨fun a f => ?_,fun d _ => exact_bias p c d⟩
  obtain ⟨H,h,k,w⟩ := (a (fun _ => -1)).mpr ⟨-1,fun _ => 0,by simp⟩
  obtain ⟨i,hi,b⟩ := f _ h (k ▸ inter_subset_left)
  have t : bias H i = -1 := w i hi
  unfold bias at t
  omega


end Frankl.SignedFC
