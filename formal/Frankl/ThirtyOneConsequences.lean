module

public import Frankl.ThirtyOneTest
public import Frankl.ThirtyOneClean

/-!
# From successful face tests to a gap for strict majorities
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

lemma Sample.sufficient (p : Sample V P) (f : FaceTest V P (fee V P)) : FC V P := by
  have y (i) (hi : i ∈ V) : 0 < fee V P i :=
    lt_of_lt_of_le (by norm_num) (p.floor hi)
  have n : V.Nonempty := card_pos.mp (by have := p.size; omega)
  exact fun _ k s => SingleFace.abundant p.fit (fun i x => (y i x).le)
    (sum_pos y n) f k s

lemma Sample.incompatible (p : Sample V P) (f : FaceTest V P (fee V P)) (w : P ⊆ H)
    (c : Joined H) (r : AtMostHalf V H) (z : NoSmall V H) : False := by
  have n := p.size
  have t (i) (hi : i ∈ V) : 0 < fee V P i := lt_of_lt_of_le (by norm_num) (p.floor hi)
  have b (j) (hj : j ∈ V) := (t _ hj).le
  have a (X) (x : X ∈ atoms (H ∩ V.powerset)) : 3 ≤ #X := by
    obtain ⟨y,h,_⟩ := mem_atoms.mp x
    exact z X (mem_inter.mp y).1 (mem_powerset.mp (mem_inter.mp y).2) h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #V by omega)
  have v : FC V H := subfamily (p.sufficient f) (Subset.rfl : V ⊆ V) w
  have q := minimum_margin p.fit w c (must_empty v c r) b f hi le_rfl a
  norm_num at q
  linarith only [q,t i hi,r.score_le b]

theorem gap_from_tests (d : Threshold V H) (c : Joined H) (r : AtMostHalf V H)
    (v : ∀ (W : Finset α) (P : CubeFamily α), Sample W P → FaceTest W P (fee W P)) :
    2^#V ≤ 4*#(H ∩ V.powerset) := by
  refine restore_density c r d ?_
  by_contra! h
  unfold rest at h
  obtain ⟨W,a,z,P,y,p⟩ := clean_sample (by omega)
    (threshold_delete d (free_sub V H) (free_delete c r)) c
    (r.mono sdiff_subset) (no_single V H)
  exact p.incompatible (v _ _ p) y c (r.mono (a.trans sdiff_subset)) z


end Frankl.NearQuarter
