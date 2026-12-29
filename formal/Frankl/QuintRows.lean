module

public import Frankl.QuintCenter

/-!
# Internal prescriptions of size eight on five marks
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Five (V : Finset α) (P : CubeFamily α) : Prop where
  size : #V = 5
  fit : P ⊆ V.powerset
  full : #P = 8
  empty : ∅ ∈ P
  tall : NoSmall V P
  rare : ∀ i ∈ V, #(P ∩ (V.erase i).powerset) ≤ 4

def baseRows (V : Finset α) (P : CubeFamily α) (i : α) :=
  (face₀ (V.erase i) P).erase ∅

def scale (V : Finset α) (P : CubeFamily α) (i : α) := min 8 #(coverAt V P i)

noncomputable def weights (V : Finset α) (P : CubeFamily α) (i : α) : ℝ :=
  (scale V P i:ℝ)+2

lemma Five.level (p : Five V P) (hi : i ∈ V) :
    #(V.erase i) = 4 := by rw [card_erase_of_mem hi,p.size]

lemma Five.tallLow (p : Five V P) (hi : i ∈ V) :
    Tall (V.erase i) (baseRows V P i) := by
  refine ⟨p.level hi,(erase_subset ..).trans (filter_subset ..),?_⟩
  intro X x
  obtain ⟨u,t⟩ := mem_erase.mp x
  obtain ⟨a,b⟩ := mem_face₀.mp t
  exact p.tall _ b (a.trans (erase_subset ..)) (ne_empty_iff_nonempty.mp u)

lemma Five.cols (p : Five V P) (hi : i ∈ V) :
    4 ≤ #(col P i) ∧ #(baseRows V P i) + #(col P i) = 7 := by
  have e : ∅ ∈ face₀ (V.erase i) P := mem_face₀.mpr ⟨empty_subset _,p.empty⟩
  have a := card_erase_add_one e
  have b := p.rare i hi
  have c := halves p.fit hi
  rw [p.full,face_one p.fit hi] at c
  rw [← face_zero] at b
  unfold baseRows
  omega

lemma Five.lower (p : Five V P) (_hi : i ∈ V) :
    #(col P i) ≤ scale V P i :=
  le_min ((card_le_card (filter_subset ..)).trans_eq p.full) (card_le_card (coverAt_sub p.fit i))

lemma Five.cost (p : Five V P) (i : α) (hi : i ∈ V) : 6 ≤ weights V P i := by
  have b : (4:ℝ) ≤ scale V P i := by exact_mod_cast (p.cols hi).1.trans (p.lower hi)
  rw [weights]
  linarith only [b]

lemma Five.selection (p : Five V P) (hi : i ∈ V) :
    Half V P i (face₀ (V.erase i) P) (face₁ i (V.erase i) P) := by
  have t := halves p.fit hi
  have b := (p.cols hi).1
  rw [p.full] at t
  refine ⟨Subset.rfl,Subset.rfl,?_,?_,Or.inl (face_one p.fit hi)⟩
  · rw [p.level hi,← Nat.cast_add,← t]
    norm_num
  rw [p.level hi,face_one p.fit hi]
  norm_num
  exact_mod_cast b

lemma cover_strip (V : Finset α) (A : CubeFamily α) (i : α) :
    coverAt V (A.erase ∅) i = coverAt V A i := by
  ext X
  rw [mem_coverAt,mem_coverAt]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨Y,y,u,v⟩
    exact ⟨Y,mem_of_mem_erase y,u,v⟩
  rintro ⟨Y,y,u,v⟩
  exact ⟨Y,mem_erase.mpr ⟨ne_empty_iff_nonempty.mpr ⟨_,u⟩,y⟩,u,v⟩

end Frankl.EndpointFC
