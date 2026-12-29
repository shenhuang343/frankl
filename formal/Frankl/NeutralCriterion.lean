module

public import Frankl.BiasDivisibility

/-!
# Exact integer criterion on the face of simultaneous equality
-/

@[expose] public section
namespace Frankl.NeutralFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {z y : α → ℤ}

theorem grid_transfer [Infinite α] (h : Eligible V P) (a : Neutral P z) (g : OnGrid V P z) :
    BothWays V P z := by
  obtain ⟨w,e⟩ := g
  obtain ⟨A,b,_,q⟩ := odd_block h
  let y := bias (padded (covered P) V A)
  have u : BothWays V P (fun i => w*y i) := (b.both h h.core).mul w
  have v : Neutral P (fun i => z i - w*y i) := a.minus ((b.lift_bias h.core).mul w)
  have r (i) (hi : i ∈ rest V P) : ∃ r : ℤ, z i - w*y i = 2*factor V P*r := by
    obtain ⟨k,x⟩ := e i hi
    obtain ⟨l,t⟩ := q i hi
    exact ⟨k-w*l,by unfold y;rw [x,t];ring⟩
  exact ((divisible_transfer h v r).add u).congr fun _ _ => by ring

/-- The only remaining obstructions at equality on every short row. -/
theorem neutral_iff [Infinite α] (h : Eligible V P) (a : Neutral P z) :
    Attains V P z ↔ OnGrid V P z := by
  refine ⟨fun t => grid_required t (fun _ u => a.vanish u),fun g => ?_⟩
  exact realise h.fit h.closed (grid_transfer h (a.minus (neutral_base h)) (g.sub (base_grid h))).1

theorem adds_iff [Infinite α] (h : Eligible V P) (a : Neutral P z) :
    Adds V P z ↔ OnGrid V P z := by
  refine ⟨fun b => ?_,fun g => (grid_transfer h a g).1⟩
  obtain ⟨H,c,e,t⟩ := b P h.closed (inter_eq_left.mpr h.fit)
  have f : Attains V P (fun i => bias P i + z i) := ⟨H,c,e,t⟩
  have v (i) (hi : i ∈ free V P) : bias P i + z i = 0 := by
    rw [(neutral_base h).vanish hi,a.vanish hi,zero_add]
  simpa only [add_sub_cancel_left] using (grid_required f v).sub (base_grid h)

lemma neutral_zero (P : CubeFamily α) : Neutral P (fun _ => 0) := fun _ _ _ => by simp

lemma grid_zero (V : Finset α) (P : CubeFamily α) : OnGrid V P (fun _ => 0) :=
  ⟨0,fun _ _ => ⟨0,by simp⟩⟩

theorem Eligible.tie [Infinite α] (h : Eligible V P) : Attains V P (fun _ => 0) :=
  (neutral_iff h (neutral_zero P)).mpr (grid_zero V P)

/-- If one extension has no strict majority on the marks, another ties them all. -/
theorem all_equal_iff [Infinite α] (p : P ⊆ V.powerset) (c : Joined P) :
    Attains V P (fun _ => 0) ↔ ∃ H, Joined H ∧ H ∩ V.powerset = P ∧ AtMostHalf V H := by
  refine ⟨?_,fun t => (Eligible.mk p c ((AtomFC.exact_iff p c).mp t)).tie⟩
  rintro ⟨H,b,e,g⟩
  refine ⟨H,b,e,fun i hi => ?_⟩
  have t : bias H i = 0 := g i hi
  unfold bias at t
  omega

theorem increments_iff [Infinite α] (h : Eligible V P) : Adds V P z ↔ Attains V P z := by
  constructor
  · intro a
    obtain ⟨H,c,e,b⟩ := h.tie
    obtain ⟨F,t,p,v⟩ := a H c e
    exact ⟨F,t,p,fun i hi => by rw [v i hi,b i hi,zero_add]⟩
  rintro ⟨H,c,e,b⟩
  exact (from_extension h.fit (e ▸ inter_subset_left) c).congr b


end Frankl.NeutralFC
