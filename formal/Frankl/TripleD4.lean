module

public import Frankl.TableCriteria

/-!
# Integer calculations for the triple component D4

The prescribed triples in order are 123 124 356 678.
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights

variable {α ι : Type*} [DecidableEq α] {I : Finset ι} {v : ι → Finset α}
  {b : ι → CubeFamily α} {t : ι → Fin 9 → CubeFamily α}

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def D4 : Table 9 8 where
  a := 14
  base := ![6, 6, 6, -2, -2, 6, 0, 0]
  size := ![176, 176, 184, 160, 160, 184, 160, 160, 256]
  row := ![![-80, 48, 16, 16, 0, 0, 0, 0],
    ![48, -80, 16, 16, 0, 0, 0, 0],
    ![24, 24, -72, 0, 24, 24, 0, 0],
    ![32, 32, 0, -96, 0, 0, 0, 0],
    ![0, 0, 32, 0, -96, 32, 0, 0],
    ![0, 0, 24, 0, 24, -72, 24, 24],
    ![0, 0, 0, 0, 0, 32, -96, 32],
    ![0, 0, 0, 0, 0, 32, 32, -96],
    ![0, 0, 0, 0, 0, 0, 0, 0]]
  den := 323840

def countsD4 : Fin 9 → ℕ := ![46, 46, 42, 14, 17, 35, 12, 12, 0]

def powersD4 : Fin 17 → Fin 9 → ℕ :=
  ![![47, 47, 41, 16, 19, 34, 13, 13, 0],
    ![34, 34, 28, 13, 15, 23, 10, 10, 0],
    ![39, 39, 31, 16, 19, 26, 13, 13, 0],
    ![35, 35, 26, 16, 18, 21, 12, 12, 0],
    ![40, 40, 29, 20, 24, 24, 16, 16, 0],
    ![44, 44, 31, 24, 29, 26, 20, 20, 0],
    ![18, 18, 12, 11, 13, 10, 9, 9, 0],
    ![20, 20, 13, 13, 16, 11, 11, 11, 0],
    ![36, 36, 22, 26, 31, 18, 21, 21, 0],
    ![19, 19, 11, 15, 18, 9, 12, 12, 0],
    ![23, 23, 13, 20, 25, 11, 17, 17, 0],
    ![24, 24, 13, 23, 28, 11, 20, 20, 0],
    ![33, 33, 17, 35, 42, 14, 29, 29, 0],
    ![23, 23, 11, 27, 31, 9, 21, 21, 0],
    ![24, 24, 11, 31, 36, 9, 24, 24, 0],
    ![25, 25, 11, 35, 41, 9, 28, 28, 0],
    ![14, 14, 6, 22, 26, 5, 18, 18, 0]]

lemma long_D4 : D4.rotationOK countsD4 224 := by decide +kernel

lemma small_D4 : D4.powersOK powersD4 238 := by decide +kernel

def pairOneD4 : Fin 9 → ℕ := ![8, 8, 0, 2, 5, 8, 0, 0, 0]
def pairTwoD4 : Fin 9 → ℕ := ![5, 5, 11, 2, 0, 2, 3, 3, 0]

lemma pair_D4 : D4.pairOK pairOneD4 pairTwoD4 31 := by decide +kernel

lemma first_D4 : D4.powersOK (fun i : Fin 6 => powersD4 (Fin.castLE (by decide) i)) 238 :=
  by decide +kernel

theorem use_D4 (p : Matches I v b D4 t) (d : (I : Set ι).PairwiseDisjoint v) :
    Fits (I.biUnion v) (I.biUnion b) 477 :=
  long_path d p.ground (p.longList long_D4) (p.shortPair pair_D4)
    (N:=238) (by unfold Parameters;decide) (.inr ⟨by decide,p.prefix small_D4⟩)
    (p.prefix (r:=6) first_D4)

end Frankl.RepeatedBlocks
