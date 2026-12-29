module

public import Frankl.TripleCensus

/-!
# Rates on all directions from the prescribed family and its upper closures
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma fraction_bounds (p : P ⊆ V.powerset) (c : Census V P) (hi : i ∈ V) :
    limit ≤ fraction V P i ∧ fraction V P i ≤ upperPart V P i := by
  constructor
  · rw [fraction,limit]
    exact (le_div_iff₀ (size_pos V)).mpr (by linarith only [c.one i hi])
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (coverAt_sub p i))) (size_pos V).le

lemma upper_bound (p : P ⊆ V.powerset) (c : Census V P)
    (hi : i ∈ V) (a : A ⊆ avoid V P ∅ i) :
    let M := (2:ℝ)^#(V.erase i)
    limit ≤ (M-#A)/M ∧ rateAt V P i ≤ min ((M-#A)/M) cap := by
  have b : upperPart V P i ≤ (((2:ℝ)^#(V.erase i) - #A) / 2^#(V.erase i)) := by
    rw [upperPart,size_erase hi]
    exact div_le_div_of_nonneg_right (lift_bound a) (by positivity)
  obtain ⟨v,w⟩ := fraction_bounds p c hi
  exact ⟨v.trans (w.trans b),le_min ((min_le_right ..).trans
    (by unfold rawFee;linarith only [b,w])) (min_le_left ..)⟩

lemma raw_bounds (p : P ⊆ V.powerset) (c : Census V P) (hi : i ∈ V)
    (a : A ⊆ avoid V P ∅ i) (jV : j ∈ V.erase i) :
    let M := (2:ℝ)^#(V.erase i)
    0 ≤ extra ((M-#A)/M) (mark j A/M) (rawFee V P j) := by
  have g : (#P:ℝ) = #(P ∩ ((V.erase i).erase j).powerset) + #(cross V P i j) + #(col P j) := by
    exact_mod_cast two_rows p i j
  have w := (fraction_bounds p c (mem_of_mem_erase jV)).2
  have u := cross_room p a jV
  have b := c.two _ hi _ jV
  rw [size_erase hi] at b
  have m : (0:ℝ) < 2^#(V.erase i) := by positivity
  dsimp only [extra,rawFee,limit]
  suffices 3*(39:ℝ)/148/2-((((2:ℝ)^#(V.erase i) - #A) / 2^#(V.erase i))-
      mark j A/2^#(V.erase i))/2 ≤ fraction V P j by linarith only [this,w]
  rw [fraction,size_erase hi]
  field_simp
  linarith only [g,b,u]

lemma rate_bound (p : P ⊆ V.powerset) (hi : i ∈ V) (a : A ⊆ avoid V P ∅ i)
    (jV : j ∈ V.erase i) :
    let M := (2:ℝ)^#(V.erase i)
    rateAt V P i-2*((M-#A)/M-mark j A/M)/3 ≤ min cap (rawFee V P j) := by
  have m : (0:ℝ) < 2^#(V.erase i) := by positivity
  have r := cross_room p a jV
  have s := cross_room (coverAt_fit ..) (coverAt_cut a) jV
  have t : (#(col P i):ℝ) ≤ #(cross V P i j)+#(col P j) := by exact_mod_cast one_row p i j
  have w : (#(coverAt V P i):ℝ) ≤ #(coverAt V P j)+2*#(cross V (coverAt V P i) i j) := by
    exact_mod_cast lifted_pair V P i j
  dsimp only
  apply le_min
  · have u : 0 ≤ (((2:ℝ)^#(V.erase i)-#A)/2^#(V.erase i)-mark j A/2^#(V.erase i)) :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right
        (by linarith only [r,Nat.cast_nonneg (α:=ℝ) #(cross V P i j)]) m.le)
    unfold rateAt
    linarith only [u,min_le_left cap (rawFee V P i)]
  unfold rateAt
  have z := min_le_right cap (rawFee V P i)
  suffices rawFee V P i-2*((2^#(V.erase i)-#A)/2^#(V.erase i)-
      mark j A/2^#(V.erase i))/3 ≤ rawFee V P j by linarith only [this,z]
  unfold rawFee fraction upperPart
  rw [size_erase hi]
  field_simp
  linarith only [r,s,t,w]



lemma raw_floor (p : P ⊆ V.powerset) (c : Census V P) (hi : i ∈ V) :
    limit ≤ rawFee V P i := by
  obtain ⟨u,v⟩ := fraction_bounds p c hi
  unfold rawFee
  linarith only [u,v]

lemma price_certificate (p : P ⊆ V.powerset) (c : Census V P) (hi : i ∈ V)
    (a : A ⊆ avoid V P ∅ i) :
    Prices (V.erase i) (fun j => mark j A/2^#(V.erase i)) (rawFee V P)
      (((2:ℝ)^#(V.erase i)-#A)/2^#(V.erase i)) (rateAt V P i) :=
  ⟨(upper_bound p c hi a).2, fun _ hj => raw_floor p c (mem_of_mem_erase hj),
    fun _ hj => raw_bounds p c hi a hj, fun _ hj => rate_bound p hi a hj,
    fun _ hj _ hk d => pair_bound p c hi a hj hk d⟩

noncomputable def price39 (V : Finset α) (P : CubeFamily α) (i : α) :=
  offset + rateAt V P i

lemma price_pos (p : P ⊆ V.powerset) (c : Census V P) (i : α) (hi : i ∈ V) :
    0 < price39 V P i := by
  have u : limit ≤ rateAt V P i :=
    le_min (by unfold limit cap;norm_num) (raw_floor p c hi)
  unfold price39 offset
  unfold limit at u
  linarith only [u]

theorem faces39 (p : P ⊆ V.powerset) (c : Census V P) (n : 2 ≤ #V) :
    FaceTest V P (price39 V P) := by
  intro i hi A a r
  have v : (V.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi];omega)
  exact price_test (a.trans (filter_subset ..)) r v (upper_bound p c hi a).1
    (price_certificate p c hi a)

theorem complete39 (p : P ⊆ V.powerset) (c : Census V P) (n : 2 ≤ #V) : FC V P :=
  fun _ k s => SingleFace.abundant p (fun i v => (price_pos p c i v).le)
    (sum_pos (price_pos p c) (card_pos.mp (by omega))) (faces39 p c n) k s


end Frankl.TripleFC
