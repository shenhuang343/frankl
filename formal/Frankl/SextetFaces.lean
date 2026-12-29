module

public import Frankl.SextetRows

/-!
# A common set of prices passes every single-face test on six marks
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α}

lemma Six.invoice (p : Six V P) (hi : i ∈ V) (d : lifted V P i ⊆ D)
    (r : Rising (V.erase i) D) :
    Invoice (V.erase i) D (baseRows V P i) (lengthAt V P i) #(col P i) (lengthAt V P) := by
  have t := p.selection hi
  have z := t.upper p.fit hi d r
  have b (j : α) : credit (V.erase i) (baseRows V P i) D j + #(other V P i D j)
      ≤ lengthAt V P j := by
    rw [credit,baseRows,cover_strip]
    exact t.closures hi j D
  refine ⟨p.lower hi,(p.cols hi).2,card_le_card (coverAt_sub p.fit i),?_,?_⟩
  · intro j hj
    have f := raw_room z hj
    rw [face_one p.fit hi] at f
    have := b j
    omega
  intro j hj
  have f := z.room hj
  rw [lifted_count hi] at f
  have := b j
  unfold lengthAt at *
  omega

theorem Six.bill (p : Six V P) (hi : i ∈ V) (d : lifted V P i ⊆ D)
    (r : Rising (V.erase i) D) (f : D ⊆ (V.erase i).powerset) :
    Bill (V.erase i) D (lengthAt V P i) (lengthAt V P) := by
  have a : lengthAt V P i ≤ #D := by
    have x := card_le_card d
    rw [lifted_count hi] at x
    exact x
  have y := p.invoice hi d r
  have x := (p.cols hi).1.trans y.fee
  exact y.bill ⟨p.level hi,f,r,x.trans a⟩ x a

theorem Six.faces (p : Six V P) : FaceTest V P (weight6 ∘ lengthAt V P) := by
  intro i hi B a r
  have b : B ⊆ (V.erase i).powerset := a.trans (filter_subset ..)
  have t := p.bill hi (lifted_model hi a) (rising_model b r) SingleFace.fit
  have e : (#B:ℝ) = 32 - #(model (V.erase i) B) := by
    have z := complement_size b
    rw [p.level hi] at z
    have h : (#(model (V.erase i) B):ℝ) + #B = 32 := by
      exact_mod_cast (show #(model (V.erase i) B) + #B = 32 from z)
    linarith only [h]
  rw [e,cost_eq b r,score,sum_congr (rfl : V.erase i = V.erase i)
    (fun j hj => congrArg ((weight6 ∘ lengthAt V P) j * ·) (model_mark b hj).symm)]
  exact t.paid

end Frankl.EndpointFC
