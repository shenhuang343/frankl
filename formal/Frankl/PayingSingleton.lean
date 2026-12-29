module

public import Frankl.SingleBlock

/-!
# Universal multiples in the direction of a singleton
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {x : ℕ}

lemma four_copies {n : ℕ} (u : i ∈ free V P) (k : n ≤ 2) :
    ((2^(2-n):ℕ):ℤ) * 2^(#(free V P)-1) * 2^n = 2*factor V P := by
  rw [← singleton_count u,Nat.cast_pow,Nat.cast_ofNat,mul_right_comm,← pow_add,
    Nat.sub_add_cancel k]
  ring

theorem singleton_ray [Infinite α] (h : Eligible V P) (u : i ∈ free V P)
    (p : 0 < pairCount V P) (w : Product23 (pairCount V P-2) x) :
    Adds V P (fun l => (2*factor V P*(x:ℤ))*unitAt i l) := by
  obtain ⟨A,a,n⟩ := free_test h u
  let r := min 2 (pairCount V P)
  let d := 2^(2-r)
  have k : r ≤ 2 := min_le_left _ _
  have l : r ≤ pairCount V P := min_le_right _ _
  have f : Product23 (pairCount V P-r) x := by
    rw [show pairCount V P-r = pairCount V P-2 by dsimp [r];omega]
    exact w
  obtain ⟨B,b,t,g⟩ := with_binary h (twins_paired h.criterion.1 V) Subset.rfl l f
  have c := combine_free a b
  have v := (c.toBlockTest.inc h h.core).mul d
  have y : (d:ℤ) * 2^(#(free V P)-1) * 2^r = 2*factor V P := four_copies u k
  have e : (d:ℤ) * (2^(#(free V P)-1) * (#B:ℤ)) = 2*factor V P*(x:ℤ) := by
    rw [t,← y]
    push_cast
    ring
  apply add_difference h v _ (single_grid u _)
  · apply grid_even
    intro j hj
    by_cases o : j ∈ covered P
    · have s : j ∈ twinsOf V P := mem_sdiff.mpr ⟨o,(mem_sdiff.mp hj).2⟩
      rw [bias_free_scale h a b n s,← y,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
      exact mul_dvd_mul_left _ (g j s)
    have nx : (#A:ℤ) = 2^(#(free V P)-1) := by rw [n];push_cast;rfl
    rw [pad_outer h.core.1 c.fit (mem_sdiff.mp hj).1 o,mul_sub,
      box_card (twins_disjoint V P).symm a.fit b.fit,Nat.cast_mul,nx,e]
    exact dvd_sub (dvd_mul_of_dvd_right (pair_core_size h p) _) (dvd_mul_right ..)
  have z := (c.neutral_difference h).mul (d:ℤ)
  simpa only [mul_sub,← mul_assoc,← e] using z


end Frankl.UniversalFC
