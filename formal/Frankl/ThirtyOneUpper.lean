module

public import Frankl.ThirtyOneReplacement

/-!
# Comparing upper closures with the original upper section
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}

lemma upper_difference (p : Upper V C R D G) (hi : i ∈ V) :
    let m := QuarterFC.level V D-QuarterFC.level V C
    let l := QuarterFC.level V D-QuarterFC.level V R
    let d := QuarterFC.direction V D i
    let u := QuarterFC.excess D C G i/2^#V
    let diff := ((#(G i):ℝ)-#(col C i))/2^#V
    0 ≤ diff ∧ m-QuarterFC.level V D+d+u-2*l ≤ diff ∧ m-QuarterFC.level V D+d-u ≤ diff := by
  have w : (#(col C i):ℝ) ≤ #(G i) := by exact_mod_cast card_le_card (p.sub i hi)
  have v : (#(col C i):ℝ) + #(withoutCol C i) = #C := by exact_mod_cast col_withoutCol C i
  have s := p.single hi
  dsimp only
  unfold QuarterFC.excess at s
  refine ⟨div_nonneg (sub_nonneg.mpr w) (by positivity),?_⟩
  unfold QuarterFC.level QuarterFC.direction QuarterFC.excess
  constructor
  · field_simp
    linarith only [v,s]
  field_simp
  linarith only [v,Nat.cast_nonneg (α:=ℝ) #(withoutCol C i)]

lemma upper_raw (p : Upper V C R D G) (d : D ⊆ V.powerset) (hj : j ∈ V)
    (hi : i ∈ V.erase j) :
    QuarterFC.excess D C G i + 3*(#(withoutCol C j):ℝ)/2 + QuarterFC.excess D C G j/2 ≤
      3*(2:ℝ)^#V/4 - mark j D - mark i D/2 := by
  have v := mem_of_mem_erase hi
  have b := (Nat.cast_le (α:=ℝ)).mpr (p.duplicate hj v)
  have c := (Nat.cast_le (α:=ℝ)).mpr (p.duplicate v hj)
  rw [without_swap] at b
  push_cast at b c
  unfold QuarterFC.excess
  linarith only [b,c,two_marks d hj v (mem_erase.mp hi).1.symm]

theorem upper_pair (p : Upper V C R D G) (d : D ⊆ V.powerset) (hj : j ∈ V)
    (hi : i ∈ V.erase j) :
    let m := QuarterFC.level V D-QuarterFC.level V C
    let l := QuarterFC.level V D-QuarterFC.level V R
    let x := QuarterFC.direction V D j
    let y := QuarterFC.direction V D i
    let u := QuarterFC.excess D C G j/2^#V
    let v := QuarterFC.excess D C G i/2^#V
    v ≤ 3/4-x-y/2-2*u+3*l/2 ∧
      v ≤ 3/4-x-y/2-u/2-3*(QuarterFC.level V D-x-m+u)/4 := by
  have a := upper_raw p d hj hi
  have b := p.single hj
  have z : (#(col C j):ℝ)+#(withoutCol C j)=#C := by exact_mod_cast col_withoutCol C j
  have w : (#(col C j):ℝ) ≤ #(G j) := by exact_mod_cast card_le_card (p.sub j hj)
  dsimp only
  unfold QuarterFC.level QuarterFC.direction
  constructor
  · field_simp
    linarith only [a,b]
  field_simp
  unfold QuarterFC.excess at a ⊢
  linarith only [a,z,w]


end Frankl.NearQuarter
