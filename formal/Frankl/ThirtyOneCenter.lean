module

public import Frankl.ThirtyOneEnergy

/-!
# A lower bound for the boundary of a section near the middle
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC PairFC PairGrid PairLimit PairClosure

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}

lemma near_middle (p : Cut V D) (n : V.Nonempty)
    (z : ∀ i ∈ V, QuarterFC.direction V D i ≤ 2*d)
    (lo : 11/24 ≤ QuarterFC.level V D) (hi : QuarterFC.level V D ≤ 13/24) :
    min (5/8) (3/2-4*d) ≤ rim V D := by
  obtain ⟨i,o,t⟩ := largest p n
  rcases le_total (QuarterFC.direction V D i) (1/4) with a|a
  · apply le_trans (min_le_left _ _)
    linarith only [elementary p,t,mul_le_mul_of_nonneg_right a (total_pos p),
      mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  obtain ⟨r,y,q⟩ := divide p o
  rcases le_total (QuarterFC.direction V D i) (3/8) with b|b
  · apply le_trans (min_le_left _ _)
    linarith only [q.size,b,q.upper.small (by linarith only [lo,a]),
      q.lower.reflect.small (by linarith only [hi,a])]
  apply le_trans (min_le_right _ _)
  linarith only [q.size,z i o,q.upper.tiny (by linarith only [lo,b]),
    q.lower.reflect.tiny (by linarith only [hi,b])]

lemma add_directions (p : Cut V D) (hi : i ∈ V) (hj : j ∈ V.erase i) :
    QuarterFC.direction (V.erase i) (face₀ (V.erase i) D) j +
      QuarterFC.direction (V.erase i) (face₁ i (V.erase i) D) j =
        2*QuarterFC.direction V D j := by
  have g : Cut (insert i (V.erase i)) D := by rwa [insert_erase hi]
  have o := notMem_erase i V
  have c := other_mark o g.low.fit g.high.fit j hj
  rw [← EdgeStability.split o g.fit] at c
  have cnt := card_insert_of_notMem o
  rw [insert_erase hi] at cnt
  unfold QuarterFC.direction
  rw [c,cnt,pow_succ,← add_div]
  ring

lemma density_profile (p : Cut V D) : Admissible (QuarterFC.level V D) (rim V D) := by
  simpa using p.profile.reflect



lemma cut_sides (p : Cut V D) (hi : i ∈ V) (n : 6 ≤ #V)
    (z : ∀ j ∈ V, QuarterFC.direction V D j ≤ QuarterFC.direction V D i) :
    let h := QuarterFC.level V D
    let d := QuarterFC.direction V D i
    ∃ x y, Admissible (h-d) x ∧ Admissible (h+d) y ∧
      rim V D = d+(x+y)/2 ∧ (11/24 ≤ h+d → h+d ≤ 13/24 → min (5/8) (3/2-4*d) ≤ y) := by
  have o := notMem_erase i V
  have g : Cut (insert i (V.erase i)) D := by rwa [insert_erase hi]
  have a := g.low
  have b := g.high
  have l := stack_rim o a b
  rw [← EdgeStability.split o g.fit,insert_erase hi] at l
  obtain ⟨u,v⟩ := own_level p.fit hi
  dsimp only
  rw [← u,← v]
  refine ⟨_,_,density_profile a,density_profile b,by linarith only [l],?_⟩
  refine near_middle b (card_pos.mp (by rw [card_erase_of_mem hi]; omega)) ?_
  intro j hj
  linarith only [add_directions p hi hj,z j (mem_of_mem_erase hj), PairFC.positive a.fit a.rises hj]


end Frankl.NearQuarter
