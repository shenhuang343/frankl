module

public import Frankl.SextetCopies

/-!
# Subcube counts below a six-mark prescription
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Six (V : Finset α) (P : CubeFamily α) : Prop where
  size : #V = 6
  fit : P ⊆ V.powerset
  full : #P = 16
  empty : ∅ ∈ P
  rare : ∀ i ∈ V, #(P ∩ (V.erase i).powerset) ≤ 7
  few : ∀ W ⊆ V, 2 ≤ #W → 4*#(P ∩ W.powerset) ≤ 2^#W

def lengthAt (V : Finset α) (P : CubeFamily α) (i : α) := #(coverAt V P i)

lemma Six.level (p : Six V P) (hi : i ∈ V) :
    #(V.erase i) = 5 := by rw [card_erase_of_mem hi,p.size]

lemma Six.cols (p : Six V P) (hi : i ∈ V) :
    9 ≤ #(col P i) ∧ #(baseRows V P i) + #(col P i) = 15 := by
  have e : ∅ ∈ face₀ (V.erase i) P := mem_face₀.mpr ⟨empty_subset _,p.empty⟩
  have a := card_erase_add_one e
  have b := p.rare i hi
  have c := halves p.fit hi
  rw [p.full,face_one p.fit hi] at c
  rw [← face_zero] at b
  unfold baseRows
  omega

lemma Six.selection (p : Six V P) (hi : i ∈ V) :
    Half V P i (face₀ (V.erase i) P) (face₁ i (V.erase i) P) := by
  have t := halves p.fit hi
  have b := (p.cols hi).1
  rw [p.full] at t
  refine ⟨Subset.rfl,Subset.rfl,?_,?_,Or.inl (face_one p.fit hi)⟩
  · rw [p.level hi,← Nat.cast_add,← t]
    norm_num
  rw [p.level hi,face_one p.fit hi]
  norm_num
  exact_mod_cast (show 8 ≤ #(col P i) by omega)

lemma Six.erase (p : Six V P) (u : W ⊆ V.erase i) (n : 2 ≤ #W) :
    4*(#(baseRows V P i ∩ W.powerset)+1) ≤ 2^#W := by
  have x : baseRows V P i ∩ W.powerset = (P ∩ W.powerset).erase ∅ := by
    ext Y
    rw [baseRows,mem_inter,mem_erase,mem_face₀,mem_erase,mem_inter]
    exact ⟨fun y => ⟨y.1.1,y.1.2.2,y.2⟩,fun y =>
      ⟨⟨y.1,(mem_powerset.mp y.2.2).trans u,y.2.1⟩,y.2.2⟩⟩
  have a : ∅ ∈ P ∩ W.powerset := mem_inter.mpr ⟨p.empty,by simp⟩
  rw [x,card_erase_add_one a]
  exact p.few W (u.trans (erase_subset ..)) n

lemma without_eq (u : A ⊆ V.powerset) (j : α) :
    withoutCol A j = A ∩ (V.erase j).powerset := by
  ext X
  rw [withoutCol,mem_filter,mem_inter,mem_powerset]
  exact and_congr_right fun x => ⟨fun y => subset_erase.mpr ⟨mem_powerset.mp (u x),y⟩,
    fun y => (subset_erase.mp y).2⟩

theorem Six.lower (p : Six V P) (hi : i ∈ V) :
    LowerFive (V.erase i) (baseRows V P i) := by
  have f : baseRows V P i ⊆ (V.erase i).powerset :=
    (erase_subset ..).trans (filter_subset ..)
  refine ⟨f,?_,?_⟩
  · intro j hj
    have m : #((V.erase i).erase j)=4 := by rw [card_erase_of_mem hj,p.level hi]
    have t := p.erase (erase_subset j (V.erase i)) (by omega)
    rw [m] at t
    rw [without_eq f]
    omega
  intro j hj k hk e
  have w := mem_erase.mpr ⟨e.symm,hk⟩
  have m : #(((V.erase i).erase j).erase k)=3 := by
    rw [card_erase_of_mem w,card_erase_of_mem hj,p.level hi]
  have t := p.erase ((erase_subset k _).trans (erase_subset j (V.erase i))) (by omega)
  rw [m] at t
  rw [without_eq f,without_eq inter_subset_right,inter_assoc,
    inter_eq_right.mpr (powerset_mono.mpr (erase_subset ..))]
  omega

end Frankl.EndpointFC
