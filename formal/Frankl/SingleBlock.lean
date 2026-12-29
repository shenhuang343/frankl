module

public import Frankl.PayingPair

/-!
# One prescribed singleton and the remaining free columns
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : ℤ} {x : ℕ}

lemma singleton_set (d : Deletable P) (m : Mate P i i) : Paired P {i} := by
  simpa using pair_paired d m

lemma singleton_count (u : i ∈ free V P) :
    2 * 2^(#(free V P)-1) = factor V P := by
  have t : 0 < #(free V P) := card_pos.mpr ⟨i,u⟩
  rw [factor,← pow_succ',Nat.sub_add_cancel t]

lemma free_test (h : Eligible V P) (u : i ∈ free V P) :
    ∃ A, Pays P (free V P) A i (2^(#(free V P)-1)) ∧ #A = 2^(#(free V P)-1) := by
  have d := h.criterion.1
  have a := mandatory_single d (in_free u)
  have b := full_balanced ((free_paired d V).remove a.paired)
  have v := a.product b disjoint_sdiff
  rw [union_sdiff_of_subset (singleton_subset_iff.mpr u),card_powerset,
    card_sdiff_of_subset (singleton_subset_iff.mpr u),card_singleton] at v
  refine ⟨_,by simpa using v,?_⟩
  rw [box_card disjoint_sdiff a.fit b.fit,card_powerset,
    card_sdiff_of_subset (singleton_subset_iff.mpr u),card_singleton,card_singleton,one_mul]

lemma combine_free (a : Pays P (free V P) A i q) (b : Balanced P (twinsOf V P) B) :
    Pays P (covered P) (box A B) i (q*(#B:ℤ)) := by
  have k := a.product b (twins_disjoint V P).symm
  rwa [union_comm,twins_split] at k

lemma bias_free_scale (h : Eligible V P) (a : Pays P (free V P) A i q)
    (b : Balanced P (twinsOf V P) B) (n : #A = x) {l : α} (t : l ∈ twinsOf V P) :
    bias (padded (covered P) V (box A B)) l = (x:ℤ)*bias B l := by
  rw [pad_inner h.core.1 (combine_free a b).fit (twins_sub V P t),
    box_bias_right (twins_disjoint V P).symm a.fit b.fit t,n]

lemma single_grid (u : i ∈ free V P) (q : ℤ) : OnGrid V P (fun l => q*unitAt i l) := by
  refine ⟨0,fun l t => ⟨0,?_⟩⟩
  have n : l ≠ i := fun v => (mem_sdiff.mp t).2 (v.symm ▸ u)
  simp [unitAt,n]

lemma pair_core_size (h : Eligible V P) (p : 0 < pairCount V P) :
    2*factor V P ∣ 2^#(covered P) := by
  have a := card_union_of_disjoint (twins_disjoint V P)
  rw [twins_split] at a
  have t := card_pos.mpr ((pairs_positive h).mp p)
  rw [factor,← pow_succ']
  exact pow_dvd_pow _ (by omega)


end Frankl.UniversalFC
