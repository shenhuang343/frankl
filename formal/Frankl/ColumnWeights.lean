module

public import Frankl.OppositeRows

/-!
# A sufficient test using single columns and pairs of columns
-/

@[expose] public section
namespace Frankl.DenseFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def faceSize (V : Finset α) := (2:ℝ)^(#V-1)

noncomputable def weight (V : Finset α) (P : CubeFamily α) (i : α) :=
  5 * faceSize V + 16 * #(col P i)

lemma size_erase (hi : i ∈ V) :
    faceSize V = (2:ℝ)^#(V.erase i) := by rw [faceSize,card_erase_of_mem hi]

omit [DecidableEq α] in
lemma size_pos (V : Finset α) : 0 < faceSize V := by unfold faceSize; positivity

lemma weight_pos (V : Finset α) (P : CubeFamily α) (i : α) :
    0 < weight V P i := by
  have := size_pos V
  unfold weight
  positivity

/-- Bounds on the numbers of rows meeting each one- or two-element set. -/
structure Marginals (V : Finset α) (P : CubeFamily α) : Prop where
  one : ∀ i ∈ V, 7*faceSize V ≤ 24*#(col P i)
  two : ∀ i ∈ V, ∀ j ∈ V.erase i,
    7*faceSize V + 16*#(P ∩ ((V.erase i).erase j).powerset) ≤ 16*#P

lemma price_lower (p : P ⊆ V.powerset) (h : Marginals V P) (hi : i ∈ V)
    (a : A ⊆ avoid V P ∅ i) (hj : j ∈ V.erase i) :
    4*faceSize V + 8*#A + max (16*#(col P i) - 7*faceSize V) 0 +
      8*mark j A ≤ weight V P j := by
  have e : (#(col P i):ℝ) ≤ #(cross V P i j) + #(col P j) := by exact_mod_cast one_row p i j
  have f : (#P:ℝ) = #(P ∩ ((V.erase i).erase j).powerset) + #(cross V P i j) + #(col P j) := by
    exact_mod_cast two_rows p i j
  have c := cross_room p a hj
  rw [← size_erase hi] at c
  rw [weight,← le_sub_iff_add_le,← le_sub_iff_add_le']
  exact max_le (by linarith only [c,e]) (by linarith only [c,f,h.two _ hi _ hj])

theorem pay (p : P ⊆ V.powerset) (h : Marginals V P) (hi : i ∈ V) :
    SingleFace.Pays (V.erase i) (weight V P) (weight V P i) (avoid V P ∅ i) := by
  intro A a r
  have t := h.one i hi
  rw [size_erase hi] at t
  conv_lhs => rw [weight,size_erase hi]
  refine weighted (a.trans (filter_subset ..)) r t (col_room p a) _ (fun j hj => ?_)
  rw [← size_erase hi]
  exact price_lower p h hi a hj

theorem face_test (p : P ⊆ V.powerset) (h : Marginals V P) :
    FaceTest V P (weight V P) := fun _ hi => pay p h hi

theorem sufficient (p : P ⊆ V.powerset) (h : Marginals V P) (v : V.Nonempty) :
    FC V P :=
  fun _ c s => SingleFace.abundant p (fun i _ => (weight_pos V P i).le)
    (sum_pos (fun i _ => weight_pos V P i) v) (face_test p h) c s

end Frankl.DenseFC
