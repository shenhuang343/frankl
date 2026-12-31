module

public import Frankl.PairPrincipal

/-!
# A sharp sufficient proportion above two fixed coordinates
-/

@[expose] public section
namespace Frankl.PairSharp
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree AtomFC EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

lemma short (e : Enough V A) : Short V A :=
  short_of_missed fun i hi => le_trans (e.capped i hi) (by norm_num)

theorem at_target (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (e : Reached V A) :
    FC (insert p (insert q V)) (together p q A) := by
  obtain ⟨_,d⟩ := dual_exists e
  exact d.sufficient op oq pq (short e.enough)

theorem full_face (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (a : A ⊆ V.powerset)
    (n : target ≤ QuarterFC.level V A) (l : ∀ X ∈ A, insert p (insert q X) ∈ P) :
    FC (insert p (insert q V)) P := by
  apply subfamily (at_target op oq pq ⟨a,n⟩) Subset.rfl
  intro X x
  obtain ⟨Y,y,rfl⟩ := together_mem.mp x
  exact l Y y

theorem prices (op : p ∉ V) (oq : q ∉ V) (e : Reached V A) :
    ∃ f, Recipe V A f ∧ f p = 270 ∧ f q = 270 := by
  obtain ⟨_,d⟩ := dual_exists e
  exact ⟨_,d.recipe op oq (short e.enough),by simp [PairCore.scaled],by simp [PairCore.scaled]⟩

theorem threshold_face (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (n : target ≤ QuarterFC.level V (top p q V P)) :
    FC (insert p (insert q V)) P :=
  full_face op oq pq (A:=top p q V P)
    (fun _ x => mem_powerset.mpr (top_iff.mp x).1) n (fun _ x => (top_iff.mp x).2)

theorem prescribed (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (n : target ≤ QuarterFC.level V (top p q V (unions P))) :
    FC (insert p (insert q V)) P :=
  from_unions (threshold_face op oq pq n)

theorem augmented (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (n : target ≤ QuarterFC.level V (top p q V (unions P))) (k : Joined H) (h : P ⊆ H) :
    ∃ j ∈ insert p (insert q V), #(insert ∅ H) ≤ 2*#(H.filter (j ∈ ·)) :=
  augmented_fc (threshold_face op oq pq n) k h

theorem sparse (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (v : insert p (insert q V) ⊆ U) (d : ¬ FC U P) :
    QuarterFC.level V (top p q V (unions P)) < target :=
  lt_of_not_ge fun w => d (subfamily (prescribed op oq pq w) v Subset.rfl)

theorem strict (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (n : target ≤ QuarterFC.level V (top p q V H)) (k : Joined H) (l : NoSmall (insert p (insert q V)) H) :
    ∃ j ∈ insert p (insert q V), #H < 2*#(H.filter (j ∈ ·)) := by
  let G := insert p (insert q V)
  let R := H ∩ G.powerset
  let A := top p q V H
  have fit : R ⊆ G.powerset := inter_subset_right
  have a : A ⊆ V.powerset := fun _ x => mem_powerset.mpr (top_iff.mp x).1
  have g : ∀ X ∈ A, insert p (insert q X) ∈ R := fun X x =>
    mem_inter.mpr ⟨(top_iff.mp x).2,mem_powerset.mpr
      (insert_subset_insert p (insert_subset_insert q (mem_powerset.mp (a x))))⟩
  obtain ⟨f,c,ep,eq⟩ := prices op oq ⟨a,n⟩
  have z := c.face_test op oq pq ep eq fit g
  have u (j) (hj : j ∈ G) : 0 ≤ f j :=
    le_trans (by norm_num) (price_bound c ep eq hj)
  by_contra! d
  by_cases e : ∅ ∈ H
  · have b (X) (x : X ∈ atoms R) : 3 ≤ #X := by
      obtain ⟨h,w,_⟩ := mem_atoms.mp x
      exact l X (mem_inter.mp h).1 (mem_powerset.mp (mem_inter.mp h).2) w
    have t := minimum_margin fit inter_subset_left k e u z (mem_insert_self ..) le_rfl b
    have w := AtMostHalf.score_le (V:=G) (H:=H) d u
    have j := (price_bound c ep eq (mem_insert_self ..))
    norm_num at t
    linarith only [t,w,j]
  obtain ⟨j,hj,x⟩ := threshold_face op oq pq n _ (empty_joined k) (subset_insert ..)
  rw [card_insert_of_notMem e,same_count] at x
  exact (d j hj).not_gt x

end Frankl.PairSharp
