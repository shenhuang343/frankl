module

public import Frankl.QuintTransfer

/-!
# The inclusive quarter bound with five marks
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Common restrictions in a failed prescription and in a balanced extension
without short rows. -/
structure Tight (V : Finset α) (H : CubeFamily α) : Prop where
  empty : ∅ ∈ H
  clean : NoSmall V H
  few : ∀ W ⊆ V, 2 ≤ #W → 4*#(H ∩ W.powerset) ≤ 2^#W

lemma Tight.exactly (t : Tight V H) (n : 2 ≤ #V) (d : Enough V H) :
    4*#(H ∩ V.powerset) = 2^#V :=
  le_antisymm (t.few V Subset.rfl n) d

lemma Tight.five (t : Tight V H) (n : #V = 5) (d : Enough V H) :
    Five V (H ∩ V.powerset) := by
  have y := t.exactly (by omega) d
  rw [n] at y
  refine ⟨n,inter_subset_right,by omega,mem_inter.mpr ⟨t.empty,by simp⟩,
    fun X x => t.clean _ (mem_inter.mp x).1,?_⟩
  intro i hi
  have m : #(V.erase i) = 4 := by rw [card_erase_of_mem hi,n]
  have z := t.few _ (erase_subset i V) (by omega)
  rw [m] at z
  rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr (erase_subset ..))]
  omega

lemma fail_insert (f : ¬ FC V H) : ¬ FC V (insert ∅ H) := by
  intro a
  apply f
  intro K k s
  obtain ⟨i,hi,y⟩ := a _ (FinerFC.empty_joined k) (insert_subset_insert _ s)
  rw [FinerFC.same_count] at y
  exact ⟨i,hi,(card_le_card (subset_insert ..)).trans y⟩

lemma tight_failure (f : ¬ FC V H) : Tight V (insert ∅ H) := by
  have g := fail_insert f
  refine ⟨mem_insert_self ..,?_,fun _ w n => every_ground g w n⟩
  intro X x u a
  by_contra! r
  exact g (subfamily (single_row a (by omega)) u (singleton_subset_iff.mpr x))

lemma tight_clean (n : 2 ≤ #V) (d : Enough V H) (c : Joined H)
    (r : AtMostHalf V H) (z : NoSmall V H) : Tight V H := by
  refine ⟨enough_empty n d c r,z,?_⟩
  intro W w m
  exact le_of_not_gt fun a => QuarterFC.no_clean m a c (r.mono w)
    (fun X x b => z X x (b.trans w))

lemma enough_insert (d : Enough V H) : Enough V (insert ∅ H) :=
  d.trans (Nat.mul_le_mul_left _ (card_le_card
    (inter_subset_inter (subset_insert ..) Subset.rfl)))

lemma face_fc {q : α → ℝ} (f : FaceTest V (H ∩ V.powerset) q)
    (v : V.Nonempty) (h : ∀ i ∈ V, 0 < q i) : FC V H :=
  fun _ k s => SingleFace.abundant inter_subset_right (fun i x => (h i x).le)
    (sum_pos h v) f k (inter_subset_left.trans s)

lemma face_clean {q : α → ℝ} (f : FaceTest V (H ∩ V.powerset) q)
    (v : V.Nonempty) (h : ∀ i ∈ V, 0 < q i) (c : Joined H)
    (r : AtMostHalf V H) (t : Tight V H) : False := by
  obtain ⟨i,hi⟩ := v
  have p (j) (hj : j ∈ V) := (h j hj).le
  have l (X) (x : X ∈ atoms (H ∩ V.powerset)) : 3 ≤ #X := by
    obtain ⟨y,u,_⟩ := mem_atoms.mp x
    exact t.clean X (mem_inter.mp y).1 (mem_powerset.mp (mem_inter.mp y).2) u
  have a := minimum_margin inter_subset_right inter_subset_left c t.empty p f hi le_rfl l
  norm_num at a
  linarith only [a,h i hi,r.score_le p]

theorem five (n : #V = 5) (d : 2^#V ≤ 4*#(P ∩ V.powerset)) : FC V P := by
  by_contra g
  have t := (tight_failure g).five n (enough_insert d)
  have a := face_fc t.faces (card_pos.mp (by omega : 0 < #V))
    (fun i hi => lt_of_lt_of_le (by norm_num) (t.cost i hi))
  exact fail_insert g a

theorem clean_five (n : #V = 5) (d : Enough V H) (c : Joined H)
    (r : AtMostHalf V H) (z : NoSmall V H) : False := by
  have b := tight_clean (by omega) d c r z
  have t := b.five n d
  exact face_clean t.faces (card_pos.mp (by omega))
    (fun i hi => lt_of_lt_of_le (by norm_num) (t.cost i hi)) c r b

end Frankl.EndpointFC
