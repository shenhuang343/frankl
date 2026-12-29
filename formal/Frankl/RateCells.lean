module

public import Frankl.RateIntervals

/-!
# Endpoint checks for the fifteen ranges of the count ratio
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

lemma cell0 : Cell 0 (12/5) 64 (100/199) 6 (3/100) (9/500) (17/2500) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 17 12 100 199 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 6
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell1 : Cell (12/5) (17/5) 64 (77/207) 6 (3/100) (9/500) (17/2500) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 22 17 77 207 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 6
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell2 : Cell (17/5) (19/5) 64 (91/270) 6 (3/100) (9/500) (17/2500) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 24 19 91 270 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 6
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell3 : Cell (19/5) 4 64 (66/205) 6 (37/1250) (9/500) (17/2500) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 5 4 66 205 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 6
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell4 : Cell 4 (41/10) 64 (74/235) 6 (147/5000) (9/500) (17/2500) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 51 41 74 235 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 6
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell5 : Cell (41/10) (17/4) 64 (25/82) 6 (283/10000) (9/500) (17/2500) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 21 17 25 82 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 6
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell6 : Cell (17/4) (9/2) 64 (141/487) 6 (537/20000) (9/500) (17/2500) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 11 9 141 487 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 6
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell7 : Cell (9/2) 5 64 (116/441) 6 (609/25000) (163/10000) (17/2500) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 6 5 116 441 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 6
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell8 : Cell 5 6 64 (127/571) 6 (413/20000) (1209/100000) (29/5000) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 7 6 127 571 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 6
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell9 : Cell 6 7 32 (21/109) 5 (893/50000) (1209/100000) (29/5000) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 8 7 21 109 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 5
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell10 : Cell 7 8 32 (26/153) 5 (157/10000) (267/25000) (53/10000) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 9 8 26 153 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 5
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell11 : Cell 8 (17/2) 32 (69/430) 5 (37/2500) (101/10000) (51/10000) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 19 17 69 430 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 5
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell12 : Cell (17/2) (37/4) 32 (113/763) 5 (17/1250) (931/100000) (471/100000) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 41 37 113 763 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 5
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell13 : Cell (37/4) 10 32 (70/509) 5 (63/5000) (27/3125) (437/100000) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 11 10 70 509 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 5
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

lemma cell14 : Cell 10 11 32 (29/231) 5 (229/20000) (793/100000) (1/250) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,
    ?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact (power_upper 12 11 29 231 (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
  · have h := log_dyadic 5
    norm_num at h
    exact h.ge
  intro l r z i s
  cases s <;> norm_num

end Frankl.SignedGap
