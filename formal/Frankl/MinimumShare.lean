module

public import Frankl.IndependentMean

/-!
# A positive lower bound for every position chosen by a neighbor
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r s : ℕ} {y : α → ℝ}

lemma offer_empty (h : W ⊆ X) (y : α → ℝ) :
    den #W * rate y X ≤ ∑ i ∈ W, y i := by
  rcases W.eq_empty_or_nonempty with e|e
  · simp [e,den]
  exact offer W h e y

lemma chosen_bound (h : X.Nonempty) (z : i ∈ petal y X) :
    y i ≤ (2:ℝ)^#((petal y X).erase i) * rate y X := by
  let W := petal y X
  have a := optimal y h
  have q := offer_empty ((erase_subset i W).trans a.1) y
  have e : den #W * rate y X = ∑ j ∈ W, y j := value y a.2.1
  rw [← add_sum_erase W y z,← card_erase_add_one z] at e
  unfold den at q e
  rw [pow_succ] at e
  linarith only [q,e]

lemma adjacent_bound (h : X.Nonempty) (e : X ⊆ U) (v : j ∈ petal y X)
    (z : rate y (U.erase j) < y j) :
    (2:ℝ)^#((petal y X).erase j) * rate y (U.erase j) <
      den #(petal y X) * rate y X := by
  let W := petal y X
  have a := optimal y h
  have q := offer_empty (erase_subset_erase j (a.1.trans e)) y
  rw [show den #(petal y X) * rate y X = ∑ i ∈ petal y X, y i from value y a.2.1,← add_sum_erase _ y v]
  unfold den at q
  linarith only [z,q]

lemma comparable (h : X.Nonempty) (e : X ⊆ U)
    (z : rate y (U.erase j) < y j) (a : 0 < rate y X)
    (l : #X = r+1) (m : 0 < r) :
    (2:ℝ)^r * rate y (U.erase j) < den (r+1) * rate y X := by
  let W := petal y X
  have g := optimal y h
  by_cases c : j ∈ W
  · have q := adjacent_bound h e c z
    let s := #(W.erase j)
    have b : #W=s+1 := (card_erase_add_one c).symm
    have t := card_le_card g.1
    change #W ≤ #X at t
    have d : (2:ℝ)^s ≤ 2^r :=
      pow_le_pow_right₀ (by norm_num) (show s ≤ r by omega)
    have i : 2^r*den #W ≤ (2:ℝ)^s*den (r+1) := by
      rw [b,den,den,pow_succ,pow_succ]
      linarith only [d]
    apply lt_of_mul_lt_mul_left _ (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) s)
    rw [mul_left_comm,← mul_assoc _ (den _)]
    exact (mul_lt_mul_of_pos_left q (by positivity)).trans_le
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right i a.le)
  have f := g.2.1.mono (subset_erase.mpr ⟨g.1.trans e,c⟩)
  have q := (optimal y f).2.2 _ (subset_erase.mpr ⟨g.1.trans e,c⟩) g.2.1
  have d : (2:ℝ)^r < den (r+1) := by
    rw [den,pow_succ]
    linarith only [one_lt_pow₀ (by norm_num : (1:ℝ) < 2) m.ne']
  exact (mul_le_mul_of_nonneg_left q (by positivity)).trans_lt (mul_lt_mul_of_pos_right d a)


lemma rate_positive (h : X.Nonempty) (v : ∀ i ∈ X, 0 < y i) : 0 < rate y X := by
  have a := optimal y h
  exact div_pos (sum_pos (fun i m => v _ (a.1 m)) a.2.1)
    (den_pos (card_pos.mpr a.2.1))

theorem chosen_share (u : #U = r+1) (h : 2 ≤ r)
    (v : ∀ i ∈ U, 0 < y i) (z : ∀ i ∈ U, rate y (U.erase i) < y i)
    (b : j ∈ U) (c : i ∈ petal y (U.erase j)) :
    y i < den r * rate y (U.erase i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have d : 2 ≤ #U := by omega
  have a := skip_one d b
  have f := (optimal y a).1
  have l := card_le_card f
  rw [card_erase_of_mem b,u,Nat.add_sub_cancel] at l
  have k := card_erase_add_one c
  have q : (2:ℝ)^#((petal y (U.erase j)).erase i) ≤ 2^r :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have t := rate_positive a (fun i m => v i (mem_of_mem_erase m))
  have e := mem_of_mem_erase (f c)
  have p := skip_one d e
  have x := rate_positive p (fun i m => v i (mem_of_mem_erase m))
  exact (chosen_bound a c).trans_lt ((mul_le_mul_of_nonneg_right q t.le).trans_lt
    (comparable p (erase_subset ..) (z _ b) x
      (by rw [card_erase_of_mem e,u,Nat.add_sub_cancel]) (by omega)))

end Frankl.FiniteThreshold
