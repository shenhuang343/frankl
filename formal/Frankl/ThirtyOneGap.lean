module

public import Frankl.ThirtyOneDensity

/-!
# A strict majority on the entire interval below one quarter
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC AtomFC EqualFaces Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

/-- The improved completeness bound forces a jump in density in the absence
of a strict majority on the marked columns. -/
theorem jump (d : 31*2^#V ≤ 128*#(H ∩ V.powerset)) (c : Joined H)
    (r : AtMostHalf V H) : 2^#V ≤ 4*#(H ∩ V.powerset) :=
  gap_from_tests d c r (fun _ _ p => p.faces)

theorem strict_gap (d : 31*2^#V ≤ 128*#(H ∩ V.powerset))
    (u : 4*#(H ∩ V.powerset) < 2^#V) (c : Joined H) :
    ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  by_contra! r
  exact u.not_ge (jump d c r)

theorem spectrum (n : 2 ≤ #V) (c : Joined H) (r : AtMostHalf V H) :
    let a := #(H ∩ V.powerset)
    128*a < 31*2^#V ∨ 4*a = 2^#V ∨ 2*a = 2^#V ∨ a = 2^#V := by
  dsimp only
  rcases lt_or_ge (128*#(H ∩ V.powerset)) (31*2^#V) with d|d
  · exact Or.inl d
  right
  rcases (jump d c r).eq_or_lt with y|y
  · exact Or.inl y.symm
  exact Or.inr (QuarterFC.sizes n y c r).symm

theorem classification (n : 2 ≤ #V) (d : 31*2^#V ≤ 128*#(H ∩ V.powerset))
    (c : Joined H) (r : AtMostHalf V H) :
    ∅ ∈ H ∧ #(rest V H) ≤ 4 ∧ EndpointFC.Residual (rest V H) (H ∩ (rest V H).powerset) ∧
    H ∩ V.powerset = box (H ∩ (rest V H).powerset) (free V H).powerset ∧
    (∀ X ∈ H, ∀ Y ⊆ free V H, (X \ free V H) ∪ Y ∈ H) :=
  EndpointFC.trace_product n (jump d c r) c r

theorem strict_clean (n : 5 ≤ #V) (d : 31*2^#V ≤ 128*#(H ∩ V.powerset))
    (c : Joined H) (z : NoSingle V H) :
    ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  by_contra! r
  have := EndpointFC.four_left (jump d c r) c r z
  omega

theorem strict_interval (p : P ⊆ V.powerset) (d : 31*2^#V ≤ 128*#P)
    (u : 4*#P < 2^#V) (c : Joined P) :
    ∃ i ∈ V, #P < 2*#(P.filter (i ∈ ·)) := by
  apply strict_gap _ _ c <;> rwa [inter_eq_left.mpr p]


end Frankl.NearQuarter
