module

public import Frankl.PairSideBills

/-!
# The 217/256 pair criterion on arbitrary marked subgrounds
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid AtomFC EqualFaces

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma price_bound (c : Recipe V A f) (ep : f p = 270) (eq : f q = 270)
    (hi : i ∈ insert p (insert q V)) : 135 ≤ f i := by
  rcases mem_insert.mp hi with h|h
  · rw [h,ep];norm_num
  rcases mem_insert.mp h with e|e
  · rw [e,eq];norm_num
  exact c.minimum i e

theorem full_face (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (a : A ⊆ V.powerset)
    (n : 217*2^#V ≤ 256*#A) (l : ∀ X ∈ A, insert p (insert q X) ∈ P) :
    FC (insert p (insert q V)) P := by
  let G := insert p (insert q V)
  let R := P ∩ G.powerset
  have fit : R ⊆ G.powerset := inter_subset_right
  have g : ∀ X ∈ A, insert p (insert q X) ∈ R := fun X x =>
    mem_inter.mpr ⟨l X x,mem_powerset.mpr
      (insert_subset_insert p (insert_subset_insert q (mem_powerset.mp (a x))))⟩
  obtain ⟨f,c,ep,eq⟩ := assign op oq a n
  have z := c.face_test op oq pq ep eq fit g
  have u (j) (hj : j ∈ G) : 0 < f j :=
    lt_of_lt_of_le (by norm_num) (price_bound c ep eq hj)
  intro H k h
  exact SingleFace.abundant fit (fun j hj => (u j hj).le)
    (sum_pos u (insert_nonempty ..)) z k (inter_subset_left.trans h)

theorem pair_density (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (n : 217*2^#V ≤ 256*#(top p q V P)) :
    FC (insert p (insert q V)) P :=
  full_face op oq pq (A:=top p q V P)
    (fun _ x => mem_powerset.mpr (top_iff.mp x).1) n (fun _ x => (top_iff.mp x).2)

theorem prescribed (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (n : 217*2^#V ≤ 256*#(top p q V (unions P))) :
    FC (insert p (insert q V)) P :=
  from_unions (pair_density op oq pq n)

theorem augmented (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (n : 217*2^#V ≤ 256*#(top p q V (unions P))) (k : Joined H) (h : P ⊆ H) :
    ∃ j ∈ insert p (insert q V), #(insert ∅ H) ≤ 2*#(H.filter (j ∈ ·)) :=
  augmented_fc (pair_density op oq pq n) k h

theorem sparse (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (v : insert p (insert q V) ⊆ U) (d : ¬ FC U P) :
    256*#(top p q V (unions P)) < 217*2^#V :=
  lt_of_not_ge fun w => d (subfamily (prescribed op oq pq w) v Subset.rfl)

theorem strict (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (n : 217*2^#V ≤ 256*#(top p q V H)) (k : Joined H) (l : NoSmall (insert p (insert q V)) H) :
    ∃ j ∈ insert p (insert q V), #H < 2*#(H.filter (j ∈ ·)) := by
  let G := insert p (insert q V)
  let R := H ∩ G.powerset
  let A := top p q V H
  have fit : R ⊆ G.powerset := inter_subset_right
  have a : A ⊆ V.powerset := fun _ x => mem_powerset.mpr (top_iff.mp x).1
  have g : ∀ X ∈ A, insert p (insert q X) ∈ R := fun X x =>
    mem_inter.mpr ⟨(top_iff.mp x).2,mem_powerset.mpr
      (insert_subset_insert p (insert_subset_insert q (mem_powerset.mp (a x))))⟩
  obtain ⟨f,c,ep,eq⟩ := assign op oq a n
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
  obtain ⟨j,hj,x⟩ := pair_density op oq pq n _ (empty_joined k) (subset_insert ..)
  rw [card_insert_of_notMem e,same_count] at x
  exact (d j hj).not_gt x

end Frankl.PairLimit
