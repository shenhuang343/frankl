module

public import Frankl.SectionSum

/-!
# Faces for the eleven fortieths bound
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC
open SharpFC (fraction)

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Hits (V : Finset α) (P : CubeFamily α) : Prop where
  one : ∀ i ∈ V, 11*faceSize V ≤ 40*#(col P i)
  two : ∀ i ∈ V, ∀ j ∈ V.erase i,
      33*faceSize V + 80*#(P ∩ ((V.erase i).erase j).powerset) ≤ 80*#P

lemma Hits.floor (h : Hits V P) (hi : i ∈ V) : 11/40 ≤ fraction V P i :=
  (le_div_iff₀ (size_pos V)).mpr (by linarith only [h.one i hi])

lemma both_fees {x h d : ℝ} (v : d ≤ h) (f : 33/80-(h-d)/2 ≤ x) :
    345-280*h+280*d ≤ weight x ∧ 360-480*h+480*d ≤ weight x := by
  exact ⟨le_min (by linarith only [v]) (le_max_of_le_left (by linarith only [f])),
    le_min (by linarith only [v]) (le_max_of_le_right (by linarith only [f]))⟩

lemma charges (p : P ⊆ V.powerset) (k : Hits V P) (hi : i ∈ V)
    (a : A ⊆ avoid V P ∅ i) (hj : j ∈ V.erase i) :
    let M := (2:ℝ)^#(V.erase i)
    345-280*((M-#A)/M)+280*(mark j A/M) ≤ weight (fraction V P j) ∧
    360-480*((M-#A)/M)+480*(mark j A/M) ≤ weight (fraction V P j) := by
  have f : (#P:ℝ) = #(P ∩ ((V.erase i).erase j).powerset) + #(cross V P i j) + #(col P j) := by
    exact_mod_cast two_rows p i j
  have c := cross_room p a hj
  have t := k.two i hi j hj
  have m : (0:ℝ) < 2^#(V.erase i) := by positivity
  rw [size_erase hi] at t
  dsimp only
  apply both_fees
  · exact div_le_div_of_nonneg_right (by linarith only [c,Nat.cast_nonneg (α:=ℝ) #(cross V P i j)]) m.le
  rw [fraction,size_erase hi]
  field_simp
  linarith only [c,t,f]

noncomputable def fees (V : Finset α) (P : CubeFamily α) (i : α) := weight (fraction V P i)

theorem face_bound (p : P ⊆ V.powerset) (k : Hits V P) (n : 2 ≤ #V)
    (hi : i ∈ V) (a : A ⊆ avoid V P ∅ i) (r : Rising (V.erase i) A) :
    fees V P i * #A ≤ cost (V.erase i) (fees V P) A ∧
    (cost (V.erase i) (fees V P) A ≤ fees V P i * #A →
      A = ∅ ∨ ∃ j ∈ V.erase i, 2*mark j A = 2^#(V.erase i)) := by
  have v : (V.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
  refine compare_sum (a.trans (filter_subset ..)) r v (k.floor hi) ?_ ?_ ?_ ?_
  · rw [fraction,size_erase hi]
    exact div_le_div_of_nonneg_right (col_room p a) (by positivity)
  · exact fun j hj => weight_floor (k.floor (mem_of_mem_erase hj))
  · exact fun j hj => (charges p k hi a hj).1
  exact fun j hj => (charges p k hi a hj).2

theorem faces (p : P ⊆ V.powerset) (k : Hits V P) (n : 2 ≤ #V) :
    FaceTest V P (fees V P) :=
  fun _ hi _ a r => (face_bound p k n hi a r).1

theorem complete (p : P ⊆ V.powerset) (k : Hits V P) (n : 2 ≤ #V) : FC V P := by
  have a (i) (hi : i ∈ V) : 0 < weight (fraction V P i) := by
    linarith only [weight_floor (k.floor hi)]
  exact fun _ c s => SingleFace.abundant p (fun i u => (a i u).le)
    (sum_pos a (card_pos.mp (by omega))) (faces p k n) c s

end Frankl.DeepFC
