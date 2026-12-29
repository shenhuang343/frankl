module

public import Frankl.NoPairs

/-!
# The converse when all short blocks are singletons
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n : ℕ} {y z : α → ℤ}

lemma use_grid (u : OnGrid V P z) (e : ∀ l ∈ rest V P, y l = z l) : OnGrid V P y := by
  obtain ⟨w,t⟩ := u
  exact ⟨w,fun i hi => by rw [e _ hi];exact t i hi⟩

lemma pure_ray [Infinite α] (h : Eligible V P) (p : pairCount V P = 0)
    (d : pureScale #(free V P) #(rest V P) ∣ n) (hi : i ∈ covered P) :
    Adds V P (fun l => (n:ℤ)*unitAt i l) := by
  have e := no_pairs h p
  have u := (show i ∈ free V P by rwa [e])
  obtain ⟨A,a,k⟩ := free_test h u
  obtain ⟨m,w⟩ := (pure_free ..).trans d
  have v : (n:ℤ) = (m:ℤ)*2^(#(free V P)-1) := by rw [w];push_cast;ring
  have b : Pays P (covered P) A i (2^(#(free V P)-1)) := by
    convert a using 1
    exact e.symm
  have t := (b.toBlockTest.inc h h.core).mul m
  apply add_difference h t _ (single_grid u _)
  · apply use_grid (pure_grid d (fun _ => 1))
    intro l r
    have f := mem_sdiff.mp r
    have o : l ∉ covered P := by rw [← e];exact f.2
    rw [pad_outer h.core.1 b.fit f.1 o,← e,← factor,← singleton_count u,k,
      Nat.cast_pow,Nat.cast_ofNat,v]
    ring
  have y := (b.neutral_difference h).mul (m:ℤ)
  simpa only [mul_sub,← mul_assoc,v] using y

theorem pure_iff [Infinite α] (h : Eligible V P) (p : pairCount V P = 0) :
    Universal V P n ↔ pureScale #(free V P) #(rest V P) ∣ n :=
  ⟨pure_needed,fun d => of_rays h (pure_grid d) (fun _ hi => pure_ray h p d hi)⟩


end Frankl.UniversalFC
