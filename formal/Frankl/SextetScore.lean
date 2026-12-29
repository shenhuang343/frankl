module

public import Frankl.SextetWeight

/-!
# Keeping one or two higher prices in the sum
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D : CubeFamily α} {m : α → ℕ} {w : ℕ} {a b : ℝ}

lemma Bill.flat (v : Bill V D w m) : 75*total V D ≤ score V (weight6 ∘ m) D := by
  rw [score,FinerFC.total,mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (weight_low _) (v.pos i hi)

lemma Bill.focus (v : Bill V D w m) (hi : i ∈ V) (x : a ≤ weight6 (m i))
    (y : ∀ j ∈ V, i ≠ j → 0 < mark j D → b ≤ weight6 (m j)) :
    a*mark i D + b*(total V D - mark i D) ≤ score V (weight6 ∘ m) D := by
  rw [score,FinerFC.total,← add_sum_erase _ _ hi,← add_sum_erase _ _ hi,
    add_sub_cancel_left,mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right x (v.pos i hi)) (sum_le_sum fun j hj => ?_)
  obtain ⟨e,h⟩ := mem_erase.mp hj
  rcases (v.pos j h).eq_or_lt with t|t
  · rw [← t,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (y j h e.symm t) t.le

lemma Bill.single (v : Bill V D w m) (hi : i ∈ V) (x : a ≤ weight6 (m i)) :
    a*mark i D + 75*(total V D - mark i D) ≤ score V (weight6 ∘ m) D :=
  v.focus hi x fun j _ _ _ => weight_low (m j)

lemma Bill.twice (v : Bill V D w m) (hi : i ∈ V) (hj : j ∈ V) (e : i ≠ j)
    (x : a ≤ weight6 (m i)) (y : b ≤ weight6 (m j)) :
    75*total V D + (a-75)*mark i D + (b-75)*mark j D ≤ score V (weight6 ∘ m) D := by
  let f := fun k => (weight6 (m k) - 75)*mark k D
  have z : {i,j} ⊆ V := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have u := sum_le_sum_of_subset_of_nonneg (f:=f) z
    (fun k hk _ => mul_nonneg (sub_nonneg.mpr (weight_low _)) (v.pos k hk))
  have t : ∑ k ∈ V, f k = score V (weight6 ∘ m) D - 75*total V D := by
    simp only [f,sub_mul,sum_sub_distrib,← mul_sum,FinerFC.total,score,Function.comp_apply]
  rw [t,sum_pair e] at u
  unfold f at u
  linarith only [u,mul_le_mul_of_nonneg_right x (v.pos i hi),
    mul_le_mul_of_nonneg_right y (v.pos j hj)]

lemma Bill.atPeak (v : Bill V D w m) (hi : i ∈ V) (u : mark i D = #D) :
    12 ≤ m i ∧ w ≤ m i := by
  have e := mark_without D i
  rw [u] at e
  have z : #(withoutCol D i) = 0 := by exact_mod_cast (show (#(withoutCol D i):ℝ)=0 by
    linarith only [e])
  have a := v.rest _ hi
  have b := v.lift _ hi
  rw [z] at a b
  omega

lemma omit_bound (i : α) (D : CubeFamily α) {k : ℕ} (b : (#D:ℝ)-2*k ≤ mark i D) :
    #(withoutCol D i) ≤ k := by
  exact_mod_cast (show (#(withoutCol D i):ℝ) ≤ k by linarith only [mark_without D i,b])

lemma omit_pos {k : ℕ} (h : #D ≤ 2*k+2) (b : 0 < mark i D) : #(withoutCol D i) ≤ k := by
  have a : (#D:ℝ) ≤ 2*k+2 := by exact_mod_cast h
  have t : #(withoutCol D i) < k+1 := by
    exact_mod_cast (show (#(withoutCol D i):ℝ) < k+1 by linarith only [mark_without D i,b,a])
  omega

end Frankl.EndpointFC
