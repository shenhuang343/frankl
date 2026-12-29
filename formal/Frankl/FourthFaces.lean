module

public import Frankl.FourthCount

/-!
# A single vector of capped column weights for all increasing cuts
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D R : CubeFamily α} {F G : α → CubeFamily α}

variable {g q f u L μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

lemma make_frame (p : Dense V P) (hi : i ∈ V) (v : Half V P i A C)
    (d : lifted V P i ⊆ D) (r : Rising (V.erase i) D) (f : D ⊆ (V.erase i).powerset) :
    Frame (V.erase i) A C D (lifted V P i) (coverAt (V.erase i) A) (other V P i D)
      (price V P) (price V P i) :=
  ⟨v.lower p hi,v.upper p.fit hi d r,f,v.counted,v.quarter,v.own p.fit hi,
    min_le_left ..,fun _ x => p.price (mem_of_mem_erase x),fun j _ y => v.charge p.fit hi j y D⟩

lemma model_cost (b : B ⊆ V.powerset) (r : Rising V B)
    (w : x*(1-level V (model V B)) ≤ dot V (direction V (model V B)) q) :
    x * #B ≤ cost V q B := by
  have e : dot V (direction V (model V B)) q = cost V q B / 2^#V := by
    rw [cost_eq b r,score,dot,sum_div]
    apply sum_congr rfl
    intro j hj
    rw [direction,model_mark b hj]
    ring
  rw [level_model b,e,level,← mul_div_assoc] at w
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2^#V)).mp w

theorem all_faces (p : Dense V P) : FaceTest V P (price V P) := by
  intro i hi B a r
  obtain ⟨A,C,v⟩ := p.choose hi
  have b : B ⊆ (V.erase i).powerset := a.trans (filter_subset ..)
  have u := rising_model b r
  have y := make_frame p hi v (lifted_model hi a) u SingleFace.fit
  have n : 6 ≤ #(V.erase i) := by have := p.size; have := card_erase_add_one hi;omega
  exact model_cost b r (y.weighted u n)

/-- The total and all smaller subcube counts may meet the quarter exactly. -/
theorem complete (p : Dense V P) : FC V P := by
  have y (i) (hi : i ∈ V) : 0 < price V P i :=
    lt_of_lt_of_le (by norm_num) (p.price hi)
  have n : V.Nonempty := card_pos.mp (by have := p.size;omega)
  exact fun _ k s => SingleFace.abundant p.fit (fun i x => (y i x).le)
    (sum_pos y n) (all_faces p) k s


end Frankl.QuarterFC
