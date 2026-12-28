module

public import Frankl.HalfCube

/-!
# Exact lower bounds on dyadic distances at power-of-two sizes
-/

@[expose] public section
namespace Frankl.EdgeStability
open Finset LocalWeights AverageGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {d j₀ : ℕ}

theorem equal_size (a : A ⊆ V.powerset) (c : Box V C) (m : #A = 2^d)
    (e : #C = #A) (near : 3*dist A C ≤ 2*#A)
    (p : 0 < j₀) (far : #A ≤ 2^j₀*dist A C) :
    j₀*#A + 2^j₀*arcs A ≤ 2^j₀*(d*#A) := by
  let k := #(A \ C)
  have b := card_sdiff_add_card_inter A C
  have q := card_sdiff_add_card_inter C A
  rw [inter_comm] at q
  have eq : dist A C = 2*k := by unfold dist k; omega
  rw [eq] at near far
  have u : 3*k ≤ 2^d := by omega
  have g : #(A ∩ C) = 2^d-k := by unfold k; omega
  have t := internal_external a c
  rw [g] at t
  change arcs A ≤ 2*Frankl.F (2^d-k) + 2*Frankl.F k + 2*k at t
  have x := F_complement d k (by omega)
  have v := StopProfile.full_cube d
  rw [m] at far ⊢
  have r : arcs A + 2*(d*k) ≤ d*2^d + (2*k+4*Frankl.F k) := by omega
  have h := Nat.mul_le_mul_left (2^j₀) r
  rw [Nat.mul_add (2^j₀),Nat.mul_add (2^j₀) _ (2*k+4*Frankl.F k)] at h
  have := dyadic_profile d j₀ k p u far
  omega

lemma which_power {r : ℕ} (x : 2^r < 2^d + 2^d) (y : 2^d < 3*2^r) :
    r=d ∨ r+1=d := by
  by_cases b : d+1 ≤ r
  · have t := Nat.pow_le_pow_right (by decide : 0 < 2) b
    rw [pow_succ] at t
    omega
  by_cases f : r+2 ≤ d
  · have t := Nat.pow_le_pow_right (by decide : 0 < 2) f
    rw [pow_succ,pow_succ] at t
    omega
  omega

lemma power_excess (m : #A = 2^d) : excess A = (#A:ℝ)*d - arcs A := by
  have l := log_width d (m:=1) (by norm_num)
  rw [div_one,show lg 1=0 by simp [lg],sub_zero] at l
  unfold excess
  rw [m]
  push_cast
  rw [l]

theorem same_dimension (a : A ⊆ V.powerset) (m : #A = 2^d)
    (few : 2*arcs A + #A > 2*(d*#A)) :
    ∃ C, Box V C ∧ #C = #A ∧ 3*dist A C < 2*#A := by
  have ne : A.Nonempty := card_pos.mp (by rw [m]; positivity)
  obtain ⟨C,c,g⟩ := nearby_cube a ne
  rw [power_excess m] at g
  have q : 2*(↑d*(#A:ℝ)) < 2*(arcs A:ℝ) + #A := by exact_mod_cast few
  have k := mul_le_mul_of_nonneg_right rate_lower (Nat.cast_nonneg (α:=ℝ) (dist A C))
  have close : 3*dist A C < 2*#A := by
    exact_mod_cast (show 3*(dist A C:ℝ) < 2*#A by linarith only [q,g,k])
  have s₁ := size_diff A C
  have s₂ := size_diff C A
  rw [symm] at s₂
  obtain ⟨S,s,W,rfl⟩ := c
  have z := tile_size s W
  rcases which_power (r:=#S) (d:=d) (by omega) (by omega) with l|l
  · exact ⟨_,⟨S,s,W,rfl⟩,by rw [z,l,m],close⟩
  have f : #A = 2*2^#S := by rw [m,← l,pow_succ']
  by_contra! none
  have far (i : α) (u : i ∈ V) (n : i ∉ S) :
      2*#(A ∩ tile V (insert i S) W) ≤ 3*2^#S := by
    have t := insert_subset u s
    have w : #(tile V (insert i S) W) = #A := by
      rw [tile_size t,card_insert_of_notMem n,pow_succ',f]
    have j := none _ ⟨insert i S,t,W,rfl⟩ w
    have h := dist_balance A (tile V (insert i S) W)
    omega
  have r := half_cube a s W f close far
  rw [← l,f] at few
  omega

/-- The lower bound for every positive dyadic index, with distances tested
only against subcubes of the same size. -/
theorem dyadic (a : A ⊆ V.powerset) (m : #A = 2^d) (p : 0 < j₀)
    (far : ∀ C, Box V C → #C = #A → #A ≤ 2^j₀*dist A C) :
    j₀*#A + 2^j₀*arcs A ≤ 2^j₀*(d*#A) := by
  by_cases k : 2*arcs A + #A > 2*(d*#A)
  · obtain ⟨C,c,e,u⟩ := same_dimension a m k
    exact equal_size a c m e u.le p (far _ c e)
  nlinarith only [Nat.mul_le_mul_left (2^j₀) (le_of_not_gt k),
    Nat.mul_le_mul_right #A (dyadic_rate p)]

end Frankl.EdgeStability
