module

public import Frankl.ExactLabels
public import Frankl.ExactPlan

/-!
# The prescribed internal family and exact majority pattern
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a : α → ℕ} {T : α → CubeFamily α} {L : Finset α} {r s : ℕ}

def names (V : Finset α) : Finset (Option α) := insert none (V.image some)

lemma names_size (V : Finset α) : #(names V) = #V+1 := by
  rw [names,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective α)]

lemma with_base (b : Valid V P a T) (p : P ⊆ V.powerset) (c : Joined P)
    (v : V ⊆ L) (n : #V + (bits V P+s) ≤ #L)
    (h : 0 < r) (l : #V+1 ≤ s.choose r) :
    ∃ F ⊆ L.powerset, Joined F ∧ F ∩ V.powerset = P ∧
      ∀ j ∈ V, mark j F = value V P a T j := by
  let m : Option α → ℕ := fun i => Option.elim i (scale (covered P)-1) a
  let D : Option α → CubeFamily α := fun i => Option.elim i P T
  have g (i) (hi : i ∈ names V) : D i ⊆ V.powerset ∧ Joined (D i) ∧ P ⊆ D i := by
    rcases mem_insert.mp hi with e|e
    · subst i
      exact ⟨p,c,Subset.rfl⟩
    obtain ⟨j,jv,rfl⟩ := mem_image.mp e
    exact b.1 j jv
  have t (i) (hi : i ∈ names V) : m i ≤ 2^bits V P := by
    rcases mem_insert.mp hi with e|e
    · subst i
      exact scale_fit V P
    obtain ⟨j,jv,rfl⟩ := mem_image.mp e
    exact b.2.1 j jv
  obtain ⟨F,f,k,u,w⟩ := encode_fixed p c g v n h (by rwa [names_size]) t
  refine ⟨F,f,k,u,fun j hj => ?_⟩
  rw [w j hj,names,sum_insert (by simp),sum_image (Set.injOn_of_injective (Option.some_injective α))]
  change mark j P + (((scale (covered P) - 1 : ℕ):ℝ) * mark j P +
    ∑ x ∈ V, (a x:ℝ)*mark j (T x)) = _
  rw [Nat.cast_sub (show 1 ≤ scale (covered P) from by unfold scale;exact Nat.one_le_iff_ne_zero.mpr (by positivity)),
    Nat.cast_one,value]
  ring

/-- Covered columns have equality. All the others are strictly below half. -/
def Pattern (V : Finset α) (P F : CubeFamily α) :=
  Joined F ∧ F ∩ V.powerset = P ∧
    (∀ i ∈ covered P, 2*#(F.filter (i ∈ ·)) = #F) ∧
    (∀ i ∈ leftOver V P, 2*#(F.filter (i ∈ ·)) < #F)

lemma Pattern.half (u : Pattern V P H) : AtMostHalf V H := by
  intro j hj
  by_cases b : j ∈ covered P
  · exact (u.2.2.1 j b).le
  exact (u.2.2.2 j (mem_sdiff.mpr ⟨hj,b⟩)).le

theorem realize_on (p : P ⊆ V.powerset) (c : Joined P) (d : Deletable P)
    (f : ¬ Certificate (leftOver V P) (P ∩ (leftOver V P).powerset))
    (v : V ⊆ L) (n : #V + (bits V P+s) ≤ #L)
    (h : 0 < r) (l : #V+1 ≤ s.choose r) :
    ∃ F ⊆ L.powerset, Pattern V P F := by
  obtain ⟨a,T,b⟩ := plan p c d f
  obtain ⟨F,u,k,e,w⟩ := with_base b p c v n h l
  refine ⟨F,u,k,e,fun i hi => ?_,fun i hi => ?_⟩
  · have g := (w i (covered_sub p hi)).trans (b.2.2.1 i hi)
    rw [mark_eq,sub_eq_zero] at g
    exact_mod_cast g
  have g := (w i (mem_sdiff.mp hi).1).trans_lt (b.2.2.2 i hi)
  rw [mark_eq,sub_neg] at g
  exact_mod_cast g

end Frankl.AtomFC
