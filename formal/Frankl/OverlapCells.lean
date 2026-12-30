module

public import Frankl.BiasAddition
public import Frankl.RelabelTests

/-!
# Local families on two triples with two common points
-/

@[expose] public section
namespace Frankl.TwoTriples
open Finset LocalWeights StopEvents SingleFace SignedFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


abbrev Row := Finset (Fin 4)
abbrev Cells := CubeFamily (Fin 4)

def cube : Cells := univ.powerset
def spine : Row := {0,1}
def ends : Row := {2,3}
def left : Row := {0,1,2}
def right : Row := {0,1,3}
def required : Cells := {left,right,univ}
def core : Cells := insert ∅ required
def middle : Cells := core ∪ ends.powerset
def wingL : Cells := required ∪ left.powerset
def wingR : Cells := required ∪ right.powerset

def low (p q : Fin 4) := cube.filter (fun X => p ∉ X ∧ q ∉ X)
def high (p q : Fin 4) := cube.filter (fun X => p ∈ X ∧ q ∈ X)

def gap (B : Cells) (p q : Fin 4) : ℤ :=
  (#(B ∩ high p q):ℤ) - #(B ∩ low p q)

def centre (B : Cells) := gap B 0 1
def total (B : Cells) := centre B + gap B 2 3
def cost (B : Cells) : ℤ := (#B:ℤ) + 7*centre B + 24*total B

variable {B L : Cells} {T Z : Row} {p q : Fin 4}

lemma in_cube (T : Row) : T ∈ cube := mem_powerset.mpr (subset_univ _)

lemma low_iff : T ∈ low p q ↔ p ∉ T ∧ q ∉ T := by
  simp only [low,mem_filter,in_cube,true_and]

lemma high_iff : T ∈ high p q ↔ p ∈ T ∧ q ∈ T := by
  simp only [high,mem_filter,in_cube,true_and]

lemma charge_pair (B : Cells) (p q : Fin 4) :
    bias B p + bias B q = 2*gap B p q := by
  let E := B.filter (p ∈ ·)
  let F := B.filter (q ∈ ·)
  have a : E ∩ F = B ∩ high p q := by
    ext
    simp only [E,F,mem_inter,mem_filter,high_iff]
    tauto
  have b : B \ (E ∪ F) = B ∩ low p q := by
    ext
    simp only [E,F,mem_sdiff,mem_inter,mem_union,mem_filter,low_iff]
    tauto
  have s : E ∪ F ⊆ B := union_subset (filter_subset ..) (filter_subset ..)
  have z := card_sdiff_add_card_eq_card s
  have y := card_union_add_card_inter E F
  rw [gap,← a,← b]
  change 2*(#E:ℤ)-#B+(2*(#F:ℤ)-#B) = _
  omega

lemma core_rows : #core=4 ∧ centre core=2 ∧ total core=2 ∧ cost core=66 := by
  decide +kernel

lemma centre_rows : #middle=7 ∧ centre middle=(-1) ∧ total middle=0 ∧ cost middle=0 := by
  decide +kernel

lemma wing_rows : #wingL=10 ∧ #wingR=10 ∧ centre wingL=2 ∧ centre wingR=2 ∧
    total wingL=(-1) ∧ total wingR=(-1) ∧ cost wingL=0 ∧ cost wingR=0 := by
  decide +kernel

lemma all_rows : #cube=16 ∧ centre cube=0 ∧ total cube=0 ∧ cost cube=16 := by
  decide +kernel

end Frankl.TwoTriples
