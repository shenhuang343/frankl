module

public import Frankl.BlockProduct

/-!
# Projecting Frankl-completeness to a transversal
-/

@[expose] public section
namespace Frankl.Restricted
open Finset LocalWeights StopEvents Classes SingleFace

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ}

lemma cube_score (V : Finset α) (q : α → ℝ) : score V q V.powerset = 0 := by
  exact sum_eq_zero fun _ hj => by rw [cube_mark hj,mul_zero]

lemma cube_joined (V : Finset α) : Joined V.powerset :=
  fun _ a _ b => mem_powerset.mpr (union_subset (mem_powerset.mp a) (mem_powerset.mp b))

theorem downward (d : Disjoint V W) (p : P ⊆ V.powerset)
    (s : Q ⊆ box P W.powerset)
    (h : Extensions (V ∪ W) Q q) : FaceTest V P q := by
  apply necessary p
  intro H a c b _
  have u : Q ⊆ box H W.powerset := by
    intro X x
    obtain ⟨Y,y,Z,z,rfl⟩ := box_elim (s x)
    exact box_intro (b y) z
  have e := h _ (box_closed c (cube_joined W)) u
  rw [box_score d a Subset.rfl,cube_score,mul_zero,add_zero,card_powerset] at e
  exact nonneg_of_mul_nonneg_right e (by positivity)

lemma no_empty : ∅ ∉ box (V.powerset.erase ∅) W.powerset := by
  intro t
  obtain ⟨X,x,Y,_,e⟩ := box_elim t
  exact (mem_erase.mp x).1 (union_eq_empty.mp e).1

lemma omit_face (V W : Finset α) :
    Joined (insert ∅ (box (V.powerset.erase ∅) W.powerset)) := by
  have c : Joined (V.powerset.erase ∅) := by
    intro X x Y y
    exact mem_erase.mpr ⟨fun g => (mem_erase.mp x).1 (union_eq_empty.mp g).1,
      cube_joined V _ (mem_erase.mp x).2 _ (mem_erase.mp y).2⟩
  intro X x Y y
  rcases mem_insert.mp x with rfl|a
  · simpa using y
  rcases mem_insert.mp y with rfl|b
  · simpa using x
  exact mem_insert_of_mem (box_closed c (cube_joined W) _ a _ b)

theorem positive_on_transversal (d : Disjoint V W) (p : P ⊆ V.powerset) (n : ∅ ∉ P)
    (s : Q ⊆ box P W.powerset) (u : q ∈ simplex (V ∪ W))
    (h : Extensions (V ∪ W) Q q) : 0 < ∑ i ∈ V, q i := by
  let B := box (V.powerset.erase ∅) W.powerset
  have a : Q ⊆ insert ∅ B := by
    intro X x
    obtain ⟨Y,y,Z,z,rfl⟩ := box_elim (s x)
    exact mem_insert_of_mem (box_intro
      (mem_erase.mpr ⟨fun e => n (e ▸ y),p y⟩) z)
  have g := h _ (omit_face V W) a
  have b : ∅ ∉ B := no_empty
  have k : ∑ i ∈ V ∪ W, q i = 1 := u.2
  have e : score (V ∪ W) q (insert ∅ B) = -1 + score (V ∪ W) q B := by
    simp only [score,mark,sum_insert b,notMem_empty,ite_false,mul_add,sum_add_distrib,
      mul_neg,mul_one,sum_neg_distrib,k]
  rw [e,box_score d (erase_subset ..) Subset.rfl,cube_score,mul_zero,add_zero] at g
  by_contra! r
  have o : ∀ i ∈ V, q i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => u.1.1 i : ∀ i ∈ V, 0 ≤ q i)).mp
      (le_antisymm r (sum_nonneg fun i _ => u.1.1 i))
  have y : score V q (V.powerset.erase ∅) = 0 :=
    sum_eq_zero fun i hi => by rw [o _ hi,zero_mul]
  rw [y] at g
  norm_num at g

/-- Every prescribed row has a nonempty part on V. Extension to fresh
coordinates cannot repair the lack of FC on those traces. -/
theorem hitting [Infinite α] (d : Disjoint V W) (v : V.Nonempty)
    (p : P ⊆ V.powerset) (n : ∅ ∉ P) (s : Q ⊆ box P W.powerset)
    (c : FC (V ∪ W) Q) : FC V P := by
  have r := s.trans (box_fit p Subset.rfl)
  obtain ⟨q,u,t⟩ := (iff_certificate r (v.mono subset_union_left)).mp c
  have z := (extension_faces r (fun i _ => u.1.1 i)).mpr t
  exact fun F a b => abundant p (fun i _ => u.1.1 i)
    (positive_on_transversal d p n s u z) (downward d p s z) a b

end Frankl.Restricted
