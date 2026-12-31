module

public import Frankl.ThirtyOneSample
public import Frankl.QuarterProduct

/-!
# Reduction for a family with no strict majority on the marked columns
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC AtomFC EqualFaces Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

lemma threshold_delete (d : Threshold V H) (u : U ⊆ V) (f : ∀ X ∈ H, X \ U ∈ H) :
    Threshold (V \ U) H := by
  have a := split_bound (P:=U.powerset) (V:=V) f
    (fun _ _ _ => mem_powerset.mpr inter_subset_right)
  rw [card_powerset] at a
  unfold Threshold at *
  rw [← card_sdiff_add_card_eq_card u,pow_add,← mul_assoc] at d
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^#U by positivity)
  rw [mul_assoc 128]
  exact d.trans (Nat.mul_le_mul_left _ a)

lemma least_clean (m : 7 ≤ #W) (g : Threshold W H)
    (o : ∀ U ⊆ W, 5 ≤ #U → Threshold U H → #W ≤ #U)
    (c : Joined H) (r : AtMostHalf W H) : NoSmall W H := by
  intro U y w l
  by_contra! h
  have b := threshold_delete g w (fun _ z => small_retract c r y w (by omega) z)
  have := card_pos.mpr l
  have := card_sdiff_add_card_eq_card w
  have := o (W \ U) sdiff_subset (by omega) b
  omega

theorem clean_sample (n : 5 ≤ #V) (d : Threshold V H) (c : Joined H)
    (r : AtMostHalf V H) (z : NoSingle V H) :
    ∃ W ⊆ V, NoSmall W H ∧ ∃ A ⊆ H, Sample W A := by
  obtain ⟨W,b,k,g,o⟩ := least_ground n d
  have m : 7 ≤ #W := by
    by_contra! h
    have := EndpointFC.four_left (small_rounding (by omega) g) c (r.mono b) (z.mono b)
    omega
  have q := least_clean m g o c (r.mono b)
  refine ⟨W,b,q,sample_on m g o ?_⟩
  intro U l h
  exact le_of_not_gt fun a => QuarterFC.no_clean h a c (r.mono (l.trans b))
    (fun X x u => q X x (u.trans l))

lemma free_count (c : Joined H) (r : AtMostHalf V H) :
    #(H ∩ V.powerset) = #(H ∩ (rest V H).powerset)*2^#(free V H) := by
  have z : Disjoint (rest V H) (free V H) :=
    disjoint_left.mpr (fun _ v => (mem_sdiff.mp v).2)
  rw [EndpointFC.internal_product c r,Restricted.box_card z inter_subset_right Subset.rfl,
    card_powerset]

lemma restore_density (c : Joined H) (r : AtMostHalf V H) (d : Threshold V H)
    (s : #(rest V H) ≤ 6) : 2^#V ≤ 4*#(H ∩ V.powerset) := by
  have y := small_rounding s (threshold_delete d (free_sub V H) (free_delete c r))
  have a : #(rest V H)+#(free V H)=#V := card_sdiff_add_card_eq_card (free_sub V H)
  rw [free_count c r,← a,pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ y


end Frankl.NearQuarter
