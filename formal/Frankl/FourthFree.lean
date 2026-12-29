module

public import Frankl.FourthSharp

/-!
# The number of marks left after removing free coordinates at the endpoint
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


abbrev Enough (V : Finset α) (H : CubeFamily α) :=
  2^#V ≤ 4*#(H ∩ V.powerset)

lemma enough_drop (d : Enough V H) (u : U ⊆ V) (f : ∀ X ∈ H, X \ U ∈ H) :
    Enough (V \ U) H := by
  have a := split_bound (P:=U.powerset) (V:=V) f
    (fun _ _ _ => mem_powerset.mpr inter_subset_right)
  rw [card_powerset] at a
  unfold Enough at *
  rw [← card_sdiff_add_card_eq_card u,pow_add] at d
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^#U by positivity)
  rw [mul_assoc]
  exact d.trans (Nat.mul_le_mul_left _ a)

lemma enough_empty (n : 2 ≤ #V) (d : Enough V H) (c : Joined H) (r : AtMostHalf V H) :
    ∅ ∈ H := by
  by_contra v
  have z : (insert ∅ H ∩ V.powerset) = insert ∅ (H ∩ V.powerset) := by
    ext
    simp
  have a : Above V (insert ∅ H) := by
    rw [Above,z,card_insert_of_notMem (fun x => v (mem_inter.mp x).1)]
    unfold Enough at d
    omega
  obtain ⟨i,hi,w⟩ := quarter n a _ (FinerFC.empty_joined c) Subset.rfl
  rw [FinerFC.same_count,card_insert_of_notMem v] at w
  have := r i hi
  omega

lemma strict_delete (c : Joined H) (r : AtMostHalf V H) (z : NoSingle V H)
    (u : U ⊆ V) (p : U ∈ H) (k : #U = 2) :
    #(H ∩ V.powerset) < #(H ∩ (V \ U).powerset)*2^#U := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #U by omega)
  have e : ∅ ∈ H := by simpa using small_retract c r p u k.le p
  have f (X) (x : X ∈ insert {i} H) : X \ U ∈ insert {i} H := by
    rcases mem_insert.mp x with rfl|y
    · rw [sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hi)]
      exact mem_insert_of_mem e
    exact mem_insert_of_mem (small_retract c r p u k.le y)
  have v : (insert {i} H ∩ V.powerset) = insert {i} (H ∩ V.powerset) := by
    ext X
    by_cases q : X = {i} <;> simp [q,u hi]
  have w : (insert {i} H ∩ (V \ U).powerset) = H ∩ (V \ U).powerset := by
    ext X
    by_cases q : X = {i} <;> simp [q,hi]
  have a := split_bound (P:=U.powerset) (V:=V) f
    (fun _ _ _ => mem_powerset.mpr inter_subset_right)
  rw [v,card_insert_of_notMem (fun x => z i (u hi) (mem_inter.mp x).1),w,card_powerset] at a
  exact a



lemma above_pair (d : Enough V H) (c : Joined H) (r : AtMostHalf V H) (z : NoSingle V H)
    (u : U ⊆ V) (p : U ∈ H) (k : #U = 2) :
    Above (V \ U) H := by
  have a := strict_delete c r z u p k
  unfold Enough at d
  unfold Above
  rw [← card_sdiff_add_card_eq_card u,pow_add] at d
  suffices t : 2^#(V \ U)*2^#U < 4*#(H ∩ (V \ U).powerset)*2^#U from
    Nat.lt_of_mul_lt_mul_right t
  rw [mul_assoc]
  exact d.trans_lt (Nat.mul_lt_mul_of_pos_left a (by decide))

lemma above_two (d : Above V H) (c : Joined H) (r : AtMostHalf V H) (z : NoSingle V H) :
    #V ≤ 1 ∨ (#V = 2 ∧ V ∈ H) := by
  by_cases a : #V ≤ 1
  · exact Or.inl a
  have b : ∅ ∈ H := must_empty (quarter (by omega) d) c r
  have h := half_or_more d c r
  exact residual z (by unfold EqualFaces.Dense;omega) c b r

theorem pair_limit (d : Enough V H) (c : Joined H) (r : AtMostHalf V H)
    (z : NoSingle V H) (u : U ⊆ V) (p : U ∈ H) (k : #U = 2) :
    #V ≤ 3 ∨ (#V = 4 ∧ V \ U ∈ H) := by
  have t := card_sdiff_add_card_eq_card u
  rcases above_two (above_pair d c r z u p k) c (r.mono sdiff_subset)
      (z.mono sdiff_subset) with a|⟨a,b⟩
  · exact Or.inl (by omega)
  exact Or.inr ⟨by omega,b⟩

lemma five_clean (d : Enough V H) (c : Joined H) (r : AtMostHalf V H)
    (z : NoSingle V H) (n : 5 ≤ #V) : NoSmall V H := by
  intro X x w h
  have a := large_row z x w (ne_empty_iff_nonempty.mpr h)
  by_contra! b
  rcases pair_limit d c r z w x (by omega) with t|⟨t,_⟩ <;> omega

theorem six_left (d : Enough V H) (c : Joined H) (r : AtMostHalf V H)
    (z : NoSingle V H) : #V ≤ 6 := by
  by_contra! n
  exact no_clean_large n d c r (five_clean d c r z (by omega))

theorem free_structure (n : 2 ≤ #V) (d : 2^#V ≤ 4*#(H ∩ V.powerset))
    (c : Joined H) (r : AtMostHalf V H) :
    ∅ ∈ H ∧ #(rest V H) ≤ 6 ∧
    (∀ X ∈ H, ∀ Y ⊆ free V H, (X \ free V H) ∪ Y ∈ H) :=
  ⟨enough_empty n d c r,
    six_left (enough_drop d (free_sub V H) (free_delete c r)) c
      (r.mono sdiff_subset) (no_single V H),
    fun _ x _ y => free_product c r x y⟩


end Frankl.QuarterFC
