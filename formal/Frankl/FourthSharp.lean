module

public import Frankl.FourthEquality
public import Frankl.MorrisTests

/-!
# The small exceptions at density exactly one quarter
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def onThree : CubeFamily ℕ := {∅,{1,2,3}}
def onFour : CubeFamily ℕ := {∅,{1,2,3},{1,2,4},{1,2,3,4}}

def potential4 (i : ℕ) := if i ≤ 2 then 4 else 3

theorem two_columns :
    ∃ (V : Finset ℕ) (P : CubeFamily ℕ), #V = 2 ∧ 4*#P=2^#V ∧ P ⊆ V.powerset ∧
      Joined P ∧ ∅ ∈ P ∧ ¬ FC V P := by
  refine ⟨{1,2},{∅},by decide,by decide,by decide,?_,by decide,?_⟩
  · unfold LocalWeights.Joined
    decide
  exact strict_negative ⟨1,by decide⟩ (by decide) (fun _ => 1) (by decide)
    (by decide +kernel)

theorem three_columns :
    ∃ (V : Finset ℕ) (P : CubeFamily ℕ), #V = 3 ∧ 4*#P=2^#V ∧ P ⊆ V.powerset ∧
      Joined P ∧ ∅ ∈ P ∧ V ∈ P ∧ ¬ FC V P := by
  refine ⟨{1,2,3},onThree,by decide,by decide,by decide,?_,by decide,by decide,?_⟩
  · unfold LocalWeights.Joined
    decide +kernel
  exact strict_negative ⟨1,by decide⟩ (by decide) (fun _ => 1) (by decide)
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem four_columns :
    ∃ (V : Finset ℕ) (P : CubeFamily ℕ), #V = 4 ∧ 4*#P=2^#V ∧ P ⊆ V.powerset ∧
      Joined P ∧ ∅ ∈ P ∧ V ∈ P ∧ ¬ FC V P := by
  refine ⟨{1,2,3,4},onFour,by decide,by decide,by decide,?_,by decide,by decide,?_⟩
  · unfold LocalWeights.Joined
    decide +kernel
  exact strict_negative ⟨1,by decide⟩ (by decide) potential4 (by decide)
    (by decide +kernel)


end Frankl.QuarterFC
