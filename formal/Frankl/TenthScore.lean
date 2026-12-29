module

public import Frankl.SingletonLevel

/-!
# The sharp upper score at eleven fifths for large first levels
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma free_rate (V : Finset α) (A B : CubeFamily α) :
    Admits V (avoid V A B) 0 1 := by
  intro i t
  refine ⟨filter_subset ..,rising V A B i,?_⟩
  intro k _
  let n := #(V.erase i)
  let j := 2^n-k
  have r : j ≤ 2^n := Nat.sub_le ..
  have e : 0 ≤ phi n j := by
    by_cases d : 3*j ≤ 2*2^n
    · exact le_trans (by positivity) (minimum d)
    rw [← reflection r]
    exact le_trans (by positivity) (minimum (by omega))
  unfold phi at e
  change 0*k+1*(2*Frankl.F j) ≤ 1*(n*j)
  omega

lemma original_charge (p : B ⊆ V.powerset) (h : Stable A B) :
    change V (dual V B) 1 - MinimumShadow.cost (dual V B) ≤ surplus V B := by
  simpa [unpaid,MinimumShadow.cost] using
    payment_dual p h (free_rate V A B) (by decide) (by decide) 1 zero_le_one

lemma first_level (p : C ⊆ V.powerset) (c : Closed C) (h : 3*#(domain C) ≤ 2^#V) :
    2*(#C:ℝ) + min (#(singles C)/2:ℝ) (2^#V/4-#(singles C)) ≤ change V C 1 := by
  rcases next_height V C (n:=1) (by decide) with u|u
  · norm_num at u
    have r : Order 1 1 1 1 (1/2) 1 := by
      constructor <;> norm_num
    have z := intervals c p h (all_narrow ..) u r
    rw [(top_height C).1,(top_height C).2] at z
    linarith only [z,min_le_right (#(singles C)/2:ℝ) ((2:ℝ)^#V/4-#(singles C))]
  norm_num at u
  have r : Order (1/2) 0 1 (1/2) 0 0 := by
    constructor <;> norm_num
  have z := intervals c p h u (all_wide ..) r
  rw [(top_height C).1,(top_height C).2] at z
  linarith only [z,min_le_left (#(singles C)/2:ℝ) ((2:ℝ)^#V/4-#(singles C))]


theorem nested (p : B ⊆ V.powerset) (h : Stable A B) (s : 3*#(cone V B) ≤ 2^#V) :
    2*(#B:ℝ) + min (#(FullRows.inside V B)/2:ℝ) (2^#V/4-#(FullRows.inside V B))
      - (#(cone V B)-#(FullRows.inside V B):ℝ)/2 ≤ surplus V B := by
  have d := first_level (dual_cube V B) (dual_closed V h.1)
    (by rwa [ClassAverage.opposite p h.1])
  rw [dual_size p,number_singles p h.1] at d
  linarith only [d,original_charge p h,dual_half p h.1]

lemma both (p : B ⊆ V.powerset) (c : Joined B) (s : 3*#(cone V B) ≤ 2^#V) :
    2*(#B:ℝ) - (#(cone V B)-#(FullRows.inside V B):ℝ)/2 ≤ surplus V B ∧
      2*(#B:ℝ) ≤ #(cone V B)+(#(FullRows.inside V B):ℝ) := by
  refine ⟨by linarith only [lower_two p c s,dual_half p c],?_⟩
  exact_mod_cast doubles p c

theorem at_three (p : B ⊆ V.powerset) (c : Joined B) (s : 3*#(cone V B) ≤ 2^#V) :
    3*(#B:ℝ) - surplus V B ≤ #(cone V B) := by
  obtain ⟨u,v⟩ := both p c s
  linarith only [u,v]

theorem tenth_large (p : B ⊆ V.powerset) (h : Stable A B) (s : 3*#(cone V B) ≤ 2^#V)
    (l : 2^#V ≤ 9*#(FullRows.inside V B)) :
    11/5*(#B:ℝ) - surplus V B ≤ 1/10*2^#V := by
  have sc : 3*(#(cone V B):ℝ) ≤ 2^#V := by exact_mod_cast s
  have lc : (2:ℝ)^#V ≤ 9*#(FullRows.inside V B) := by exact_mod_cast l
  obtain ⟨u,v⟩ := both p h.1 s
  have t := nested p h s
  rcases le_total (2^#V:ℝ) (4*#(FullRows.inside V B)) with w|w
  · linarith only [sc,u,v,w]
  rw [min_def] at t
  split at t <;> linarith only [t,v,sc,lc,w]

end Frankl.DenseLimit
