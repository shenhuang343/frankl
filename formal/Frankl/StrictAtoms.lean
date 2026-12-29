module

public import Frankl.AtomCover

/-!
# Every complete internal family without one- or two-element rows forces strict majority
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {k : ℕ}

theorem minimum_margin (p : P ⊆ V.powerset) (s : P ⊆ H) (c : Joined H) (e : ∅ ∈ H)
    (u : ∀ j ∈ V, 0 ≤ q j) (f : FaceTest V P q) (hi : i ∈ V)
    (b : 3 ≤ k) (l : ∀ X ∈ atoms (H ∩ V.powerset), k ≤ #X) :
    2/7 * (k * q i) ≤ score V q H := by
  have t (X) (x : X ∈ atoms (H ∩ V.powerset)) :=
    And.intro (mem_atoms.mp x) (b.trans (l X x))
  have m := atom_mass (V:=V) inter_subset_right (subset_inter s p) u f hi l
  refine (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 2/7)).trans
    (le_trans ?_ (extension_bound p s c e u f t))
  rw [mul_sum]
  refine sum_le_sum fun X x => mul_le_mul_of_nonneg_right (gain_min (t X x).2) ?_
  exact sum_nonneg fun j hj => u j (mem_powerset.mp (mem_inter.mp (t X x).1.mem).2 hj)

def NoSmall (V : Finset α) (H : CubeFamily α) :=
  ∀ X ∈ H, X ⊆ V → X.Nonempty → 3 ≤ #X

lemma forced_by_certificate (p : P ⊆ V.powerset) (a : Certificate V P)
    (s : P ⊆ H) (c : Joined H) (r : AtMostHalf V H) (t : NoSmall V H) : False := by
  have e : ∅ ∈ H := by
    by_contra z
    obtain ⟨i,hi,b⟩ := certificate_suffices p a _ (FinerFC.empty_joined c)
      (s.trans (subset_insert ..))
    rw [FinerFC.same_count,card_insert_of_notMem z] at b
    have := r i hi
    omega
  obtain ⟨q,g,f⟩ := a
  have u (j) (_ : j ∈ V) : 0 ≤ q j := g.1.1 j
  have w : ∃ i ∈ V, 0 < q i := by
    by_contra! z
    have m := sum_nonpos z
    rw [show ∑ i ∈ V, q i = 1 from g.2] at m
    norm_num at m
  obtain ⟨i,hi,m⟩ := w
  have b (X) (x : X ∈ atoms (H ∩ V.powerset)) : 3 ≤ #X := by
    obtain ⟨h,l,_⟩ := mem_atoms.mp x
    exact t X (mem_inter.mp h).1 (mem_powerset.mp (mem_inter.mp h).2) l
  have z := minimum_margin p s c e u f hi le_rfl b
  norm_num at z
  linarith only [z,m,r.score_le u]

/-- The completeness test is used on P. Short rows are excluded from the
whole internal part of H. -/
theorem strict_majority [Infinite α] (p : P ⊆ V.powerset) (a : FC V P)
    (s : P ⊆ H) (c : Joined H) (t : NoSmall V H) :
    ∃ i ∈ V, #H < 2*#(H.filter (i ∈ ·)) := by
  obtain ⟨i,hi,_⟩ := a H c s
  by_contra! z
  exact forced_by_certificate p ((iff_certificate p ⟨i,hi⟩).mp a) s c z t

theorem remaining_incomplete [Infinite α] (c : Joined H) (r : AtMostHalf V H)
    (t : NoSmall V H) : ¬FC V (H ∩ V.powerset) := by
  intro a
  obtain ⟨i,hi,y⟩ := strict_majority inter_subset_right a inter_subset_left c t
  exact y.not_ge (r i hi)

end Frankl.AtomFC
