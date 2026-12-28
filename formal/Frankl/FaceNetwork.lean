module

public import Frankl.DeficitEnergy

/-!
# An extended linear formulation for arbitrary prescribed families
-/

@[expose] public section
namespace Frankl.SingleFace
open Finset LocalWeights StopEvents Classes SinkFlow

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {t : ℝ}

def arcs (V : Finset α) := V ×ˢ V.powerset

def target (e : α × Finset α) := insert e.1 e.2

/-- The only variables apart from q are indexed by the displayed finite
arc set. Self loops have no effect. -/
def Route (S : Finset α) (q : α → ℝ) (t : ℝ) (B : CubeFamily α) :=
  ∃ f : α × Finset α → ℝ,
    (∀ e ∈ arcs S, 0 ≤ f e ∧ f e ≤ q e.1) ∧
    ∀ X ∈ B, t ≤ net (arcs S) Prod.snd target f X

lemma finite_variables (p : 0 ≤ q) :
    Route S q t B ↔ Meets (arcs S) Prod.snd target (fun e => q e.1) B (fun _ => t) := by
  constructor
  · rintro ⟨f,d,h⟩
    let g := fun e => if e ∈ arcs S then f e else 0
    have l : g ∈ Set.Icc 0 (fun e => q e.1) := by
      constructor
      · intro e
        by_cases u : e ∈ arcs S
        · simpa [g,u] using (d _ u).1
        simp [g,u]
      intro e
      by_cases u : e ∈ arcs S
      · simpa [g,u] using (d _ u).2
      simpa [g,u] using (p e.1 : 0 ≤ q e.1)
    refine ⟨g,l,fun X x => (h X x).trans_eq ?_⟩
    exact sum_congr rfl fun e he => by simp [g,he]
  rintro ⟨f,l,h⟩
  exact ⟨f,fun e _ => ⟨l.1 e,l.2 e⟩,h⟩

lemma price (V : Finset α) (A : CubeFamily α) (q : α → ℝ) :
    capacity (arcs V) Prod.snd target (fun e => q e.1) A = cost V q A := by
  rw [capacity,arcs,sum_product,cost]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun X _ => by
    by_cases a : X ∈ A <;> by_cases b : insert i X ∈ A <;> simp [target,enter,a,b]

theorem route_iff (p : 0 ≤ q) (d : B ⊆ S.powerset) (r : Rising S B) :
    Route S q t B ↔ Pays S q t B := by
  rw [finite_variables p,feasible (q:=fun e : α × Finset α => q e.1) (fun e => p e.1)]
  simp only [price,sum_const,nsmul_eq_mul]
  constructor
  · intro g A h _
    rw [mul_comm]
    exact g A h
  intro g A h
  rw [mul_comm]
  exact extend (fun i _ => p i) d r g A h

def Network (V : Finset α) (P : CubeFamily α) (q : α → ℝ) : Prop :=
  ∀ i ∈ V, Route (V.erase i) q (q i) (avoid V P ∅ i)

theorem network_iff (V : Finset α) (P : CubeFamily α) (p : 0 ≤ q) :
    Network V P q ↔ FaceTest V P q := by
  unfold Network FaceTest
  exact forall_congr' fun i => forall_congr' fun _ =>
    route_iff p (filter_subset ..) (rising V P ∅ i)

theorem network_fixed (p : P ⊆ V.powerset) (w : 0 ≤ q) :
    Extensions V P q ↔ Network V P q :=
  (extension_faces p fun i _ => w i).trans (network_iff V P w).symm

theorem network_complete [Infinite α] (p : P ⊆ V.powerset) (v : V.Nonempty) :
    FC V P ↔ ∃ q ∈ simplex V, Network V P q := by
  rw [iff_certificate p v,Certificate]
  exact exists_congr fun q => and_congr_right fun h => (network_iff V P h.1.1).symm

end Frankl.SingleFace
