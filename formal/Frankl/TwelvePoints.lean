module

public import Frankl.RelabelTests
public import Frankl.ReadP1
public import Frankl.ReadP2
public import Frankl.ReadP3
public import Frankl.ReadP4
public import Frankl.ReadD2
public import Frankl.ReadD3
public import Frankl.ReadD4

/-!
# Twelve new points for every disjoint union of the seven triple systems
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {l n r s : ℕ}

/-- An arbitrary number of disjoint copies, including zero copies. -/
def Copies (P : CubeFamily (Fin l)) (V : Finset α) (Q : CubeFamily α) : Prop :=
  ∃ (k : ℕ) (e : Fin k → Fin l ↪ α),
    (↑(univ : Finset (Fin k)) : Set _).PairwiseDisjoint (fun i => points (e i)) ∧
    V = univ.biUnion (fun i => points (e i)) ∧ Q = univ.biUnion (fun i => rename (e i) P)

variable {D E : Finset α → CubeFamily α → Prop}

def Split (D E : Finset α → CubeFamily α → Prop) (V : Finset α) (P : CubeFamily α) : Prop :=
  ∃ U W A B, D U A ∧ E W B ∧ Disjoint U W ∧ V = U ∪ W ∧ P = A ∪ B

def Bound (D : Finset α → CubeFamily α → Prop) (r : ℕ) :=
  ∀ V P, D V P → Fits V P r

lemma Bound.add (d : Bound D r) (e : Bound E s) : Bound (Split D E) (r+s) := by
  rintro _ _ ⟨U,W,A,B,p,q,z,rfl,rfl⟩
  exact (d U A p).add (e W B q) z

lemma Fits.sub (f : Fits V P r) (q : Q ⊆ P) : Fits V Q r := by
  obtain ⟨β,u,B,R,a,x,p,w⟩ := f
  exact ⟨β,u,B,R,a,q.trans x,p,w⟩

lemma copies_bound {L : Table n l} {R : CubeFamily (Fin l)} (p : reads L R)
    (q : ∀ {k : ℕ} {I : Finset (Fin k)} {v : Fin k → Finset α}
      {b : Fin k → CubeFamily α} {t : Fin k → Fin n → CubeFamily α},
      Matches I v b L t → (I : Set (Fin k)).PairwiseDisjoint v →
      Fits (I.biUnion v) (I.biUnion b) r) : Bound (α:=α) (Copies R) r := by
  rintro _ _ ⟨k,e,d,rfl,rfl⟩
  refine (q (from_rows p univ e) d).sub fun X x => ?_
  obtain ⟨i,h,y⟩ := mem_biUnion.mp x
  exact mem_biUnion.mpr ⟨i,h,image_mono (Finset.map (e i)) (subset_unions R) y⟩

/-- The seven connected patterns from Long's classification of non-FC triples. -/
def Paths : Finset α → CubeFamily α → Prop :=
  Split (Split (Split (Copies rowsP1) (Copies rowsP2)) (Split (Copies rowsP3) (Copies rowsP4)))
    (Split (Copies rowsD2) (Split (Copies rowsD3) (Copies rowsD4)))

theorem tags_bound : Bound (α:=α) Paths 924 :=
  ((copies_bound read_P1 use_P1).add (copies_bound read_P2 use_P2) |>.add
    ((copies_bound read_P3 use_P3).add (copies_bound read_P4 use_P4))).add
    ((copies_bound read_D2 use_D2).add
      ((copies_bound read_D3 use_D3).add (copies_bound read_D4 use_D4)))

theorem twelve_points (p : Paths V P) (d : Disjoint V W) (e : #W = 12) :
    ∃ F ⊆ (V ∪ W).powerset, Joined F ∧ P ⊆ F ∧ ∀ j ∈ V, 2*#(F.filter (j ∈ ·)) < #F :=
  (tags_bound V P p).extension d e



lemma unused (V : Finset α) : Fits V ∅ 0 := by
  refine ⟨Fin 0,inferInstance,{∅},fun _ => {∅},by simp,empty_subset _,?_,?_⟩
  · refine ⟨by simp,?_,by simp,fun _ => by simp,?_,fun _ => Subset.rfl⟩
    · simp [LocalWeights.Joined]
    intro x
    exact Fin.elim0 x
  intro j _
  simp [mark]

/-- Additional marked points outside the specified triples may be absent. -/
theorem twelve_with_unused (p : Paths U P) (h : U ⊆ V) (d : Disjoint V W) (e : #W = 12) :
    ∃ F ⊆ (V ∪ W).powerset, Joined F ∧ P ⊆ F ∧ ∀ j ∈ V, 2*#(F.filter (j ∈ ·)) < #F := by
  have q := (tags_bound U P p).add (unused (V \ U)) disjoint_sdiff_self_right
  rw [union_sdiff_of_subset h,union_empty] at q
  exact q.extension d e


end Frankl.RepeatedBlocks
