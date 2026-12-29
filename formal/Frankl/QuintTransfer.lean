module

public import Frankl.QuintRows

/-!
# Combining the two closure counts to get the face inequalities
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D R : CubeFamily α} {G : α → CubeFamily α}

lemma raw_room (p : Upper V A R D G) (hi : i ∈ V) :
    #A ≤ #(G i) + #(withoutCol D i) := by
  rw [← col_withoutCol A i]
  exact Nat.add_le_add (card_le_card (p.sub i hi))
    (card_le_card (filter_subset_filter _ (p.inside.trans p.up)))

lemma Five.counts (p : Five V P) (hi : i ∈ V) (d : lifted V P i ⊆ D)
    (r : Rising (V.erase i) D) (hj : j ∈ V.erase i) :
    let a := credit (V.erase i) (baseRows V P i) D j
    let t := #(withoutCol D j)
    a + 7 ≤ #(coverAt V P j) + t + #(baseRows V P i) ∧
    a + scale V P i ≤ #(coverAt V P j) + 2*t := by
  have u := p.selection hi
  have s := u.upper p.fit hi d r
  have b : credit (V.erase i) (baseRows V P i) D j +
      #(other V P i D j) ≤ #(coverAt V P j) := by
    rw [credit,baseRows,cover_strip]
    exact u.closures hi j D
  have e := raw_room s hj
  rw [face_one p.fit hi] at e
  have f := s.room hj
  rw [lifted_count hi] at f
  have := (p.cols hi).2
  have a : scale V P i ≤ #(coverAt V P i) := min_le_right ..
  dsimp
  omega

lemma make_price {a z w m : ℕ} (D : CubeFamily α) (j : α)
    (c : a + 7 ≤ m + #(withoutCol D j) + z) (b : a + w ≤ m + 2*#(withoutCol D j)) :
    let q := ((min 8 m:ℕ):ℝ) + 2
    q = 10 ∨ (9-((#D:ℝ)-mark j D)/2 + a - z ≤ q ∧
      2+(w:ℝ)-#D+mark j D+a ≤ q) := by
  dsimp
  rcases min_choice 8 m with e|e
  · left
    rw [e]
    norm_num
  right
  rw [e]
  have f := Nat.cast_le (α:=ℝ) |>.mpr c
  have g := Nat.cast_le (α:=ℝ) |>.mpr b
  push_cast at f g
  constructor <;> linarith only [f,g,mark_without D j]

theorem Five.tariff (p : Five V P) (hi : i ∈ V) (d : lifted V P i ⊆ D)
    (r : Rising (V.erase i) D) (f : D ⊆ (V.erase i).powerset) :
    Tariff (V.erase i) D (baseRows V P i) (scale V P i) (weights V P) := by
  have m : scale V P i ≤ #D := by
    have a := card_le_card d
    rw [lifted_count hi] at a
    exact le_trans (min_le_right ..) a
  obtain ⟨l,t⟩ := p.cols hi
  have y := p.lower hi
  refine ⟨⟨p.level hi,f,r,l.trans (y.trans m)⟩,p.tallLow hi,by omega,
    min_le_left ..,m,by omega,fun j hj => p.cost j (mem_of_mem_erase hj),?_⟩
  intro j hj
  obtain ⟨a,b⟩ := p.counts hi d r hj
  exact make_price D j a b

theorem Five.faces (p : Five V P) : FaceTest V P (weights V P) := by
  intro i hi B a r
  have b : B ⊆ (V.erase i).powerset := a.trans (filter_subset ..)
  have t := p.tariff hi (lifted_model hi a) (rising_model b r) SingleFace.fit
  have u := t.paid
  have e : (#B:ℝ) = 16 - #(model (V.erase i) B) := by
    have z := complement_size b
    rw [p.level hi] at z
    have h : (#(model (V.erase i) B):ℝ) + #B = 16 := by
      exact_mod_cast (show #(model (V.erase i) B) + #B = 16 from z)
    linarith only [h]
  rw [e,cost_eq b r,score,sum_congr (rfl : V.erase i = V.erase i)
    (fun j hj => congrArg (weights V P j * ·) (model_mark b hj).symm)]
  exact u

end Frankl.EndpointFC
