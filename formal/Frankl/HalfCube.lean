module

public import Frankl.CubeOutside

/-!
# The case of a near subcube with half as many vertices
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- When every exterior deviation is small, remove one such slice recursively. -/
theorem small_slices {A : CubeFamily α} (a : A ⊆ V.powerset) (s : S ⊆ V)
    (few : ∀ i ∈ V, i ∉ S → 2*#(diff A W i) ≤ 2^#S) :
    arcs A ≤ 2*Frankl.F #(A ∩ tile V S W) + (#S+1)*#(A \ tile V S W) := by
  by_cases all : A ⊆ tile V S W
  · rw [inter_eq_left.mpr all]
    exact (edge_max a).trans (Nat.le_add_right ..)
  obtain ⟨X,x,y⟩ := not_subset.mp all
  obtain ⟨i,u,n,k⟩ := mismatch (mem_powerset.mp (a x)) y
  have pos : 0 < #(diff A W i) := card_pos.mpr ⟨X,mem_filter.mpr ⟨x,k⟩⟩
  obtain ⟨p,q,b,c,d⟩ := face_eq a W i
  have less : #(same A W i) < #A := by omega
  have g (j : α) (jv : j ∈ V) (js : j ∉ S) : 2*#(diff (same A W i) W j) ≤ 2^#S := by
    apply le_trans _ (few j jv js)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro Z z
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp z).1).1,(mem_filter.mp z).2⟩
  have t := small_slices p s g
  have v := card_sdiff_add_card_inter (same A W i) (tile V S W)
  rw [unchanged A W u n] at t v
  have f := card_sdiff_add_card_inter A (tile V S W)
  have eq : #(A \ tile V S W) = #(same A W i \ tile V S W) + #(diff A W i) := by omega
  have m := edge_max q
  have l := few i u n
  have cost := (StopProfile.simultaneous #S #(diff A W i)).2 (by omega)
  rw [eq,Nat.mul_add,Nat.succ_mul #S #(diff A W i)]
  omega
termination_by #A
decreasing_by exact less

theorem half_cube (a : A ⊆ V.powerset) (s : S ⊆ V) (W : Finset α)
    (m : #A = 2*2^#S) (near : 3*dist A (tile V S W) < 2*#A)
    (far : ∀ i ∈ V, i ∉ S → 2*#(A ∩ tile V (insert i S) W) ≤ 3*2^#S) :
    arcs A + 2^#S ≤ (#S+1)*(2*2^#S) := by
  let C := tile V S W
  have h : #C = 2^#S := tile_size s _
  let t := #(C \ A)
  have c := card_sdiff_add_card_inter C A
  rw [inter_comm,h] at c
  have d := card_sdiff_add_card_inter A C
  change 3*dist A C < 2*#A at near
  unfold dist at near
  have g : #(A ∩ C) = 2^#S-t := by unfold t; omega
  have e : #(A \ C) = 2^#S+t := by unfold t; omega
  have l : 6*t ≤ 2^#S := by unfold t; omega
  by_cases f : ∀ i ∈ V, i ∉ S → 2*#(diff A W i) ≤ 2^#S
  · have q := small_slices a s f
    change arcs A ≤ 2*Frankl.F #(A ∩ C) + (#S+1)*#(A \ C) at q
    rw [g,e] at q
    have := all_small l
    omega
  push Not at f
  obtain ⟨i,u,n,b⟩ := f
  obtain ⟨x,y,k,ar,one⟩ := face_eq a W i
  have v := internal_external x (show Box V C from ⟨S,s,W,rfl⟩)
  have z : same A W i ∩ C = A ∩ C := unchanged A W u n
  rw [z,g] at v
  have p := card_sdiff_add_card_inter (same A W i) C
  rw [z] at p
  have parts : #(diff A W i) + #(same A W i \ C) = 2^#S+t := by omega
  have j := enlarged a u n W
  have h₀ := far i u n
  have two : 2*links (same A W i) (diff A W i) ≤
      2*#(same A W i \ C)+2^#S+2*t := by
    unfold C at g ⊢
    omega
  have eq := exact_half l (by omega) parts one two
  have r := edge_max y
  omega


lemma dyadic_rate {j : ℕ} (p : 0 < j) : 2*j ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases w : j=0
    · subst j; decide
    rw [pow_succ]
    have := ih (by omega)
    omega

/-- A dyadic distance test from the exact binary edge count. -/
theorem dyadic_profile (r j k : ℕ) (p : 0 < j) (small : 3*k ≤ 2^r)
    (far : 2^r ≤ 2^j*(2*k)) :
    j*2^r + 2^j*(2*k + 4*Frankl.F k) ≤ 2^j*(2*(r*k)) := by
  induction r generalizing j with
  | zero =>
    rw [pow_zero] at small far
    rw [show k = 0 by omega] at far
    simp at far
  | succ r ih =>
    by_cases l : 2^(r+1) ≤ 6*k
    · have h := plateau l (show 3*k ≤ 2*2^(r+1) by omega)
      rw [show (2:ℤ)^(r+1) = (↑(2^(r+1):ℕ) : ℤ) by norm_cast] at h
      unfold phi at h
      have v := (StopProfile.simultaneous (r+1) k).1 small
      have y : 2^(r+1) + 2*(2*k + 4*Frankl.F k) ≤ 2*(2*((r+1)*k)) := by omega
      nlinarith only [Nat.mul_le_mul_left (2^j) y,
        Nat.mul_le_mul_right (2^(r+1)) (dyadic_rate p)]
    cases j with
    | zero => omega
    | succ j =>
      rw [pow_succ _ r,pow_succ _ j] at far
      rw [pow_succ _ r] at l
      have u : 0 < j := by
        by_contra! e
        rw [show j=0 by omega,pow_zero] at far
        omega
      have h := ih j u (by omega) (by nlinarith only [far])
      rw [pow_succ _ r,pow_succ _ j,Nat.succ_mul r k,Nat.succ_mul j]
      nlinarith only [h,far]

end Frankl.EdgeStability
