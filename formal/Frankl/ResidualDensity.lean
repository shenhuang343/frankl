module

public import Frankl.ShortAlgebra

/-!
# Every intermediate balanced density is dominated by an incomplete subfamily
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma restricted_closed (c : Joined H) (V : Finset α) : Joined (H ∩ V.powerset) := by
  intro X x Y y
  obtain ⟨a,b⟩ := mem_inter.mp x
  obtain ⟨s,t⟩ := mem_inter.mp y
  exact mem_inter.mpr ⟨c _ a _ s,mem_powerset.mpr (union_subset (mem_powerset.mp b)
    (mem_powerset.mp t))⟩

lemma residual_clean (V : Finset α) (H : CubeFamily α) :
    NoSmall (leftOver V (H ∩ V.powerset)) H := by
  intro X x s u
  obtain ⟨i,h⟩ := u
  by_contra! k
  have t := mem_inter.mpr ⟨x,mem_powerset.mpr (s.trans sdiff_subset)⟩
  exact (mem_sdiff.mp (s h)).2 (mem_covered.mpr ⟨X,t,by omega,h⟩)

theorem residual_density (c : Joined H) (r : AtMostHalf V H)
    (a b : ℕ) (v : a*2^#V ≤ b*#(H ∩ V.powerset)) :
    let W := leftOver V (H ∩ V.powerset)
    a*2^#W ≤ b*#(H ∩ W.powerset) := by
  let P := H ∩ V.powerset
  let U := covered P
  have w : U ⊆ V := covered_sub inter_subset_right
  have z := split_bound (P:=U.powerset) (V:=V) (H:=P) (fun _ x => (necessary_delete c r).project x)
    (fun _ _ _ => mem_powerset.mpr inter_subset_right)
  unfold P at z
  rw [card_powerset,inter_eq_left.mpr (show P ⊆ V.powerset from inter_subset_right),
    inter_assoc,inter_eq_right.mpr (powerset_mono.mpr (sdiff_subset (s:=V) (t:=U)))] at z
  change a*2^#(V \ U) ≤ b*#(H ∩ (V \ U).powerset)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^#U by positivity)
  rw [mul_assoc,mul_assoc,← pow_add,card_sdiff_add_card_eq_card w]
  exact v.trans (Nat.mul_le_mul_left _ z)

/-- If no nonempty row survives the deletion, the internal size is a power of two. -/
theorem short_or_residual (c : Joined H) (r : AtMostHalf V H)
    (u : (H ∩ V.powerset).Nonempty) :
    (∃ k : ℕ, #(H ∩ V.powerset) = 2^k) ∨
      3 ≤ #(leftOver V (H ∩ V.powerset)) := by
  have d := necessary_delete c r
  by_cases a : Supported (H ∩ V.powerset)
  · obtain ⟨Y,y⟩ := u
    have t := d.project y
    rw [sdiff_eq_empty_iff_subset.mpr (a Y y)] at t
    exact .inl (short_power d a (restricted_closed c V) t)
  unfold Supported at a
  push Not at a
  obtain ⟨Y,y,z⟩ := a
  have f := (mem_inter.mp (d.project y)).1
  have h := sdiff_subset_sdiff (mem_powerset.mp (mem_inter.mp y).2)
    (Subset.rfl : covered (H ∩ V.powerset) ⊆ _)
  have g := ne_empty_iff_nonempty.mp (show Y \ covered (H ∩ V.powerset) ≠ ∅ from
    fun m => z (sdiff_eq_empty_iff_subset.mp m))
  exact Or.inr ((residual_clean V H _ f h g).trans (card_le_card h))

lemma power_excluded {n k : ℕ} (a : 2^n < 4*2^k) (b : 2*2^k < 2^n) : False := by
  have t : k+1 < n := by
    by_contra! f
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) f
    rw [pow_succ] at u
    omega
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+2 ≤ n from t)
  rw [pow_add] at u
  omega

theorem intermediate (c : Joined H) (r : AtMostHalf V H)
    (a : 2^#V < 4*#(H ∩ V.powerset)) (b : 2*#(H ∩ V.powerset) < 2^#V) :
    3 ≤ #(leftOver V (H ∩ V.powerset)) := by
  refine (short_or_residual c r (card_pos.mp (by omega))).resolve_left ?_
  rintro ⟨k,e⟩
  rw [e] at a b
  exact power_excluded a b

theorem reduce_density [Infinite α] (c : Joined H) (r : AtMostHalf V H)
    (a : 2^#V < 4*#(H ∩ V.powerset)) (b : 2*#(H ∩ V.powerset) < 2^#V) :
    ∃ W ⊆ V, 3 ≤ #W ∧ NoSmall W H ∧ ¬FC W (H ∩ W.powerset) ∧
      #(H ∩ V.powerset)*2^#W ≤ 2^#V*#(H ∩ W.powerset) :=
  ⟨_,sdiff_subset,intermediate c r a b,residual_clean V H,
    remaining_incomplete c (r.mono sdiff_subset) (residual_clean V H),
    residual_density c r _ _ (by rw [mul_comm])⟩

end Frankl.AtomFC
