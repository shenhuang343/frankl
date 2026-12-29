module

public import Frankl.FourthUpperRows
public import Frankl.FourthZones

/-!
# Sufficient counts for one weighted face test
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D R : CubeFamily α} {F G : α → CubeFamily α}

variable {g q f u L B μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

structure Frame (V : Finset α) (A C D R : CubeFamily α) (F G : α → CubeFamily α)
    (q : α → ℝ) (x : ℝ) : Prop where
  low : Lower V A F
  up : Upper V C R D G
  fit : D ⊆ V.powerset
  counted : (#A:ℝ)+#C = (2:ℝ)^#V/2
  quarter : (2:ℝ)^#V/4 ≤ #C
  own : x ≤ level V C + level V R
  ceiling : x ≤ 1
  floor : ∀ i ∈ V, 1/2 ≤ q i
  charge : ∀ i ∈ V, q i ≠ 1 → (#(col A i):ℝ) + #(col C i) +
    #(F i) + #(F i \ D) + #(G i) ≤ q i * 2^#V

lemma Frame.half (p : Frame V A C D R F G q x) :
    level V A + level V C = 1/2 := by
  have m : (0:ℝ) < 2^#V := by positivity
  unfold level
  rw [← add_div,p.counted]
  field_simp

lemma Frame.cost (p : Frame V A C D R F G q x) (hi : i ∈ V) (y : q i ≠ 1) :
    1/2+direction V D i-reduced A F D i/2^#V-excess D C G i/2^#V ≤ q i := by
  have v : (#(col C i):ℝ) + #(withoutCol C i) = #C := by exact_mod_cast col_withoutCol C i
  have m : (0:ℝ) < 2^#V := by positivity
  unfold direction reduced loss excess
  field_simp
  linarith only [p.counted,p.charge _ hi y,v]

theorem Frame.raw (p : Frame V A C D R F G q x) (hj : j ∈ V) :
    Raw V j (direction V D) q (fun i => loss A F i/2^#V)
      (fun i => reduced A F D i/2^#V) (fun i => excess D C G i/2^#V)
      (level V D) (direction V D j) x (level V D-level V C) (level V D-level V R) := by
  have pos : (0:ℝ) < 2^#V := by positivity
  have a : 0 ≤ level V A := by unfold level; positivity
  have b : 1/4 ≤ level V C := by
    rw [level,le_div_iff₀ pos]
    linarith only [p.quarter]
  have t : 1/2-level V D+(level V D-level V C) = level V A := by linarith only [p.half]
  have w : level V D-(level V D-level V C)-1/4 = 1/4-level V A := by linarith only [p.half]
  refine ⟨sub_le_sub_left (level_mono V p.up.inside) _,sub_nonneg.mpr (level_mono V p.up.up),
    by rwa [t],by linarith only [b],by linarith only [p.own],p.ceiling,p.floor,?_,?_,?_,?_,
    ?_,?_,fun _ v => p.up.joint v,p.up.above hj,p.up.lower p.fit hj,
    fun _ u => p.up.adjacent p.fit hj u⟩
  · exact fun _ u y => p.cost u y
  · intro i _
    rw [t]
    exact div_le_div_of_nonneg_right (loss_le A F i) pos.le
  · rw [le_div_iff₀ pos]
    linarith only [p.low.room hj]
  · exact fun i _ => div_le_div_of_nonneg_right (reduced_le A F D i) pos.le
  · rw [w]
    exact p.low.series
  rw [w]
  exact p.low.sliced hj D

theorem Frame.weighted (p : Frame V A C D R F G q x) (r : Rising V D) (n : 6 ≤ #V) :
    x*(1-level V D) ≤ dot V (direction V D) q := by
  obtain ⟨j,d,e,s,T,v⟩ := find_geometry p.fit r n
  have z := v.head
  subst d
  exact estimate v (p.raw v.here)


end Frankl.QuarterFC
