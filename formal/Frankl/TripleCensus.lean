module

public import Frankl.TripleRows

/-!
# From three-column counts to lower bounds for two charges
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {k : α}

structure Census (V : Finset α) (P : CubeFamily α) : Prop where
  one : ∀ i ∈ V, 39*faceSize V ≤ 148*#(col P i)
  two : ∀ i ∈ V, ∀ j ∈ V.erase i,
    117*faceSize V + 296*#(P ∩ ((V.erase i).erase j).powerset) ≤ 296*#P
  three : ∀ i ∈ V, ∀ j ∈ V.erase i, ∀ k ∈ (V.erase i).erase j,
    273*faceSize V + 592*#(P ∩ (((V.erase i).erase j).erase k).powerset) ≤ 592*#P

noncomputable def upperPart (V : Finset α) (P : CubeFamily α) (i : α) :=
  (#(coverAt V P i):ℝ)/faceSize V

noncomputable def rawFee (V : Finset α) (P : CubeFamily α) (i : α) :=
  (2*fraction V P i + upperPart V P i)/3

noncomputable def rateAt (V : Finset α) (P : CubeFamily α) (i : α) :=
  min cap (rawFee V P i)

lemma triple_charge (p : P ⊆ V.powerset) (jV : j ∈ V.erase i) (k : α) :
    2*#P+#(col P i) ≤
    2*#(P ∩ (((V.erase i).erase j).erase k).powerset)+
    2*#(col P j)+#(coverAt V P k)+2*#(cross V P i j)+#(cross V P i k) := by
  have t := split_three p i j k
  have u := two_rows p i j
  have w := two_rows p j i
  rw [erase_right_comm] at w
  have b := combined_rows p jV k
  omega

lemma asymmetric_bound (p : P ⊆ V.powerset) (c : Census V P) (hi : i ∈ V)
    (a : A ⊆ avoid V P ∅ i) (jV : j ∈ V.erase i) (kV : k ∈ (V.erase i).erase j) :
    let M := (2:ℝ)^#(V.erase i)
    let h := (M-#A)/M
    7*limit/2+fraction V P i ≤
      2*fraction V P j+upperPart V P k+(h-mark j A/M)+(h-mark k A/M)/2 := by
  have b := c.three _ hi _ jV _ kV
  have e : 2*(#P:ℝ)+#(col P i) ≤
      2*#(P ∩ (((V.erase i).erase j).erase k).powerset)+
      2*#(col P j)+#(coverAt V P k)+2*#(cross V P i j)+#(cross V P i k) := by
    exact_mod_cast triple_charge p jV k
  have v := cross_room p a jV
  have w := cross_room p a (mem_of_mem_erase kV)
  rw [size_erase hi] at b
  dsimp only [fraction,upperPart,limit]
  rw [size_erase hi]
  have m : (0:ℝ) < 2^#(V.erase i) := by positivity
  field_simp
  linarith only [e,v,w,b]

lemma pair_bound (p : P ⊆ V.powerset) (c : Census V P) (hi : i ∈ V)
    (a : A ⊆ avoid V P ∅ i) (jV : j ∈ V.erase i) (kV : k ∈ V.erase i) (d : j ≠ k) :
    let M := (2:ℝ)^#(V.erase i)
    let h := (M-#A)/M
    gap h (rateAt V P i) ≤ extra h (mark j A/M) (rawFee V P j)+
      extra h (mark k A/M) (rawFee V P k) := by
  have w := asymmetric_bound p c hi a jV (mem_erase.mpr ⟨d.symm,kV⟩)
  have v := asymmetric_bound p c hi a kV (mem_erase.mpr ⟨d,jV⟩)
  have u : upperPart V P i ≤ (((2:ℝ)^#(V.erase i) - #A) / 2^#(V.erase i)) := by
    rw [upperPart,size_erase hi]
    exact div_le_div_of_nonneg_right (lift_bound a) (by positivity)
  have t := min_le_right cap (rawFee V P i)
  dsimp only [gap,extra,rateAt,rawFee] at t w v ⊢
  linarith only [w,v,u,t]


end Frankl.TripleFC
