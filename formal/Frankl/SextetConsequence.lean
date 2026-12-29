module

public import Frankl.SextetFaces

/-!
# Six marks at the quarter endpoint
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma Tight.six (t : Tight V H) (n : #V = 6) (d : Enough V H)
    (a : ∀ W ⊆ V, #W = 5 → ¬ Enough W H) :
    Six V (H ∩ V.powerset) := by
  have k := t.exactly (by omega) d
  rw [n] at k
  refine ⟨n,inter_subset_right,by omega,mem_inter.mpr ⟨t.empty,by simp⟩,?_,?_⟩
  · intro i hi
    have z : #(V.erase i) = 5 := by rw [card_erase_of_mem hi,n]
    have q := a _ (erase_subset i V) z
    rw [Enough,z] at q
    rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr (erase_subset ..))]
    omega
  intro W w b
  rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr w)]
  exact t.few _ w b

lemma positive (P : CubeFamily α) (i : α) (_hi : i ∈ V) :
    0 < (weight6 ∘ lengthAt V P) i :=
  lt_of_lt_of_le (by norm_num) (weight_low _)

theorem six (n : #V = 6) (d : 2^#V ≤ 4*#(P ∩ V.powerset)) : FC V P := by
  by_contra g
  have e := fail_insert g
  have t := (tight_failure g).six n (enough_insert d)
    (fun _ w b y => e (subfamily (five b y) w Subset.rfl))
  exact e (face_fc t.faces (card_pos.mp (by omega)) (positive _))

theorem clean_six (n : #V = 6) (d : Enough V H) (c : Joined H)
    (r : AtMostHalf V H) (z : NoSmall V H) : False := by
  have b := tight_clean (by omega) d c r z
  have t := b.six n d (fun _ w a y =>
    clean_five a y c (r.mono w) fun X x s => z X x (s.trans w))
  exact face_clean t.faces (card_pos.mp (by omega)) (positive _) c r b

end Frankl.EndpointFC
