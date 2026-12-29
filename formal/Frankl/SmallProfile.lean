module

public import Frankl.SmallDirection

/-!
# Four-dimensional edge bounds and reflection at nine rows
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α}

lemma Four.high (v : Four V D) : #D ≤ 16 := by
  have t := (card_le_card v.fit).trans_eq (card_powerset V)
  rwa [v.size] at t

lemma Four.pos (v : Four V D) (i : α) (hi : i ∈ V) :
    0 ≤ mark i D := mark_nonneg v.fit v.up hi

lemma mark_le_size (i : α) (D : CubeFamily α) : mark i D ≤ #D := by
  linarith only [mark_without D i,Nat.cast_nonneg (α:=ℝ) #(withoutCol D i)]

lemma Four.limit (v : Four V D) (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :
    mark i D + mark j D ≤ 8 := by
  have b := two_marks v.fit hi hj ne
  rw [v.size] at b
  linarith only [b,Nat.cast_nonneg (α:=ℝ) #(withoutCol (withoutCol D i) j)]

lemma Four.count (v : Four V D) : #(V.powerset \ D) + #D = 16 := by
  rw [card_sdiff_add_card_eq_card v.fit,card_powerset,v.size]
  decide

lemma Four.profile (v : Four V D) : (phi 4 #D:ℝ) ≤ total V D := by
  have h := profile_mark v.fit v.up
  have e : #(V.powerset \ D) = 2^4-#D := by have := v.count;omega
  rwa [v.size,e,reflection v.high] at h

lemma Four.mid (v : Four V D) (a : 5 ≤ #D) (b : #D ≤ 10) (c : #D ≠ 8) :
    10 ≤ total V D := by
  have f (k : ℕ) (l : 5 ≤ k) (u : k ≤ 7) : (10:ℤ) ≤ phi 4 k := by
    have t := DenseFC.middle (m:=4) (k:=k) (by omega) (by omega)
    omega
  refine le_trans ?_ v.profile
  norm_cast
  by_cases g : #D ≤ 7
  · exact f _ a g
  rw [← reflection (r:=4) v.high]
  exact f _ (by omega) (by omega)

lemma Four.last (v : Four V D) (a : 11 ≤ #D) :
    2*(16-(#D:ℝ)) ≤ total V D := by
  have b := third (r:=4) (k:=#(V.powerset \ D)) (by have := v.count;omega)
  have e : 2*(#(V.powerset \ D):ℝ) ≤ phi #V #(V.powerset \ D) := by
    rw [v.size]
    exact_mod_cast b
  have t := e.trans (profile_mark v.fit v.up)
  rw [counts v.fit,v.size] at t
  norm_num at t
  exact t

lemma complement_size (a : D ⊆ V.powerset) : #(model V D) + #D = 2^#V := by
  rw [model,card_sdiff_of_subset (dual_cube V D),card_powerset,
    show #(dual V D) = #D from card_image_of_injOn (dual_inj a)]
  exact Nat.sub_add_cancel ((card_le_card a).trans_eq (card_powerset V))

theorem Four.nine (v : Four V D) (h : #D = 9) (s : total V D < 12) :
    ∃ i ∈ V, mark i D = 7 := by
  have n : #(model V D) = 7 := by
    have t := complement_size v.fit
    rw [v.size,h] at t
    omega
  have m : Four V (model V D) := ⟨v.size,SingleFace.fit,rising_model v.fit v.up,by omega⟩
  have e : total V (model V D) = total V D :=
    sum_congr rfl fun _ w => model_mark v.fit w
  obtain ⟨i,hi,t⟩ := m.peak (by omega) (by rwa [e])
  rw [model_mark v.fit hi,n] at t
  exact ⟨i,hi,by simpa using t⟩

end Frankl.EndpointFC
