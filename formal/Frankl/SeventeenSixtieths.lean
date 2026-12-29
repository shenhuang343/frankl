module

public import Frankl.ScaledBill

/-!
# Frankl-completeness at density seventeen sixtieths
-/

@[expose] public section
namespace Frankl.FinerFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def rate (V : Finset α) (P : CubeFamily α) (i : α) :=
  7/40 * faceSize V + #(col P i)

lemma rate_pos (V : Finset α) (P : CubeFamily α) (i : α) :
    0 < rate V P i := by
  have := size_pos V
  unfold rate
  positivity

structure Hits (V : Finset α) (P : CubeFamily α) : Prop where
  one : ∀ i ∈ V, 17*faceSize V ≤ 60*#(col P i)
  two : ∀ i ∈ V, ∀ j ∈ V.erase i,
    17*faceSize V + 40*#(P ∩ ((V.erase i).erase j).powerset) ≤ 40*#P

lemma charge (p : P ⊆ V.powerset) (h : Hits V P) (hi : i ∈ V)
    (a : A ⊆ avoid V P ∅ i) (hj : j ∈ V.erase i) :
    7/40*faceSize V + max (17/40*faceSize V) (#(col P i):ℝ) -
      (faceSize V - #A)/2 + mark j A/2 ≤ rate V P j := by
  have e : (#(col P i):ℝ) ≤ #(cross V P i j) + #(col P j) := by exact_mod_cast one_row p i j
  have f : (#P:ℝ) = #(P ∩ ((V.erase i).erase j).powerset) + #(cross V P i j) + #(col P j) := by
    exact_mod_cast two_rows p i j
  have c := cross_room p a hj
  rw [← size_erase hi] at c
  rw [rate,← le_sub_iff_add_le,sub_le_iff_le_add,← le_sub_iff_add_le']
  exact max_le (by linarith only [c,f,h.two _ hi _ hj]) (by linarith only [c,e])

theorem faces (p : P ⊆ V.powerset) (h : Hits V P) (n : 2 ≤ #V) :
    FaceTest V P (rate V P) := by
  intro i hi A a r
  have v : (V.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
  have t := h.one i hi
  rw [size_erase hi] at t
  conv_lhs => rw [rate,size_erase hi]
  refine scaled (a.trans (filter_subset ..)) r v t (col_room p a) _ ?_ ?_
  · intro j hj
    rw [← size_erase hi]
    exact charge p h hi a hj
  intro j hj
  rw [← size_erase hi,rate]
  linarith only [h.one j (mem_of_mem_erase hj)]

theorem complete (p : P ⊆ V.powerset) (h : Hits V P) (n : 2 ≤ #V) :
    FC V P :=
  fun _ c s => SingleFace.abundant p (fun i _ => (rate_pos V P i).le)
    (sum_pos (fun i _ => rate_pos V P i) (card_pos.mp (by omega))) (faces p h n) c s


/-- Sufficient for a certificate even if the rows do not form a union-closed family. -/
lemma min_hits (p : P ⊆ V.powerset) (d : 17*2^#V ≤ 60*#P)
    (one : ∀ i ∈ V, 60*#(P ∩ (V.erase i).powerset) ≤ 17*2^#(V.erase i))
    (two : ∀ i ∈ V, ∀ j ∈ V.erase i,
      60*#(P ∩ ((V.erase i).erase j).powerset) ≤ 17*2^#((V.erase i).erase j)) :
    Hits V P := by
  have e (i : α) (hi : i ∈ V) : 2^#V = 2^#(V.erase i)*2 := by
    rw [← pow_succ,card_erase_add_one hi]
  constructor
  · intro i hi
    have b := one i hi
    have f := col_size p i
    rw [e i hi] at d
    rw [size_erase hi]
    exact_mod_cast (show 17*2^#(V.erase i) ≤ 60*#(col P i) by omega)
  intro i hi j hj
  have b := two i hi j hj
  have w : (2:ℕ)^#(V.erase i) = 2^#((V.erase i).erase j)*2 := by
    rw [← pow_succ,card_erase_add_one hj]
  rw [e i hi,w] at d
  rw [size_erase hi]
  exact_mod_cast (show 17*2^#(V.erase i) + 40*#(P ∩ ((V.erase i).erase j).powerset) ≤
    40*#P by omega)


/-- A subset of two or more columns with internal density at least 17/60
forces an abundant column in every finite union-closed extension. -/
theorem density (n : 2 ≤ #V) (h : 17*2^#V ≤ 60*#(P ∩ V.powerset)) :
    FC V P := by
  let D := V.powerset.filter fun W => 2 ≤ #W ∧ 17*2^#W ≤ 60*#(P ∩ W.powerset)
  have v : V ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n,h⟩
  obtain ⟨W,w,e⟩ := exists_min_image D card ⟨V,v⟩
  obtain ⟨s,m,d⟩ := mem_filter.mp w
  have t := mem_powerset.mp s
  refine subfamily (W:=W) (Q:=P ∩ W.powerset) ?_ t inter_subset_left
  by_cases b : #W ≤ 3
  · refine tiny inter_subset_right m b ?_
    rcases (show #W = 2 ∨ #W = 3 by omega) with u|u <;> rw [u] at d ⊢ <;> omega
  have l (X) (x : X ⊆ W) (r : 2 ≤ #X) (z : #X < #W) :
      60*#(P ∩ W.powerset ∩ X.powerset) ≤ 17*2^#X := by
    rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr x)]
    by_contra! g
    exact z.not_ge (e X (mem_filter.mpr ⟨mem_powerset.mpr (x.trans t),r,g.le⟩))
  refine complete inter_subset_right (min_hits inter_subset_right d ?_ ?_) m
  · intro i hi
    have := card_erase_add_one hi
    exact l _ (erase_subset ..) (by omega) (by omega)
  intro i hi j hj
  have := card_erase_add_one hi
  have := card_erase_add_one hj
  exact l _ ((erase_subset ..).trans (erase_subset ..)) (by omega) (by omega)

theorem whole (p : P ⊆ V.powerset) (n : 2 ≤ #V) (h : 17*2^#V ≤ 60*#P) :
    FC V P := density n (by rwa [inter_eq_left.mpr p])

theorem sparse (f : ¬ FC V P) (n : 2 ≤ #V) :
    60*#(P ∩ V.powerset) < 17*2^#V := lt_of_not_ge (fun h => f (density n h))

end Frankl.FinerFC
