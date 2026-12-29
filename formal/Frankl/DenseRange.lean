module

public import Frankl.DenseScores

/-!
# Two successive minimum projections in the dense range
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma base_five {n m w : ℕ} (s : n = 5) (d : Discrete n m w) :
    (n:ℝ)*m-2*w+24/5*m ≤ 884/1000*2^n := by
  subst n
  have k : (m:ℝ) ≤ 9 := by exact_mod_cast (show m ≤ 9 from d.count)
  have z : (9:ℝ)*m ≤ 2*w+21 := by exact_mod_cast (show 9*m ≤ 2*w+21 from d.four)
  norm_num
  linarith only [k,z]

theorem base (s : SmallFirst α) (cl : Joined P) (r : Reduces P) (V : Finset α)
    (k : 5 ≤ #V) :
    Base (2^#V) #(P ∩ V.powerset)
      ((#V:ℝ)*#(P ∩ V.powerset)-2*AverageGap.mass (P ∩ V.powerset))
      #(FullRows.inside V (P ∩ V.powerset)) := by
  obtain ⟨q,d⟩ := four cl r V k
  have u := FullRows.bound (closed_part cl V) (downward r inter_subset_left)
    (show P ∩ V.powerset ⊆ V.powerset from inter_subset_right) (by omega)
  refine ⟨d.le,q,?_,?_⟩
  · have h : 30*(#(P ∩ V.powerset):ℝ) ≤ 7*2^#V+15*#(FullRows.inside V (P ∩ V.powerset)) :=
      by exact_mod_cast u.main
    linarith only [h]
  intro e
  rcases k.eq_or_lt with a|a
  · rw [← CountAll.whole_weight] at e
    exact False.elim ((base_five a.symm (discrete cl r V)).not_gt e)
  exact (support s cl r V a).le

theorem lower (s : Inputs α) (cl : Joined P) (r : Reduces P) (V : Finset α)
    (k : 6 ≤ #V) :
    Lower (2^#V) #(P ∩ V.powerset)
      ((#V:ℝ)*#(P ∩ V.powerset)-2*AverageGap.mass (P ∩ V.powerset))
      #(FullRows.inside V (P ∩ V.powerset)) := by
  suffices h : _ ∧ _ from ⟨base s.first cl r V (by omega),(support s.first cl r V k).le,h.1,h.2⟩
  obtain ⟨i,u,b,t⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  let A := P ∩ (V.erase i).powerset
  let B := face₁ i (V.erase i) P
  have a : A ⊆ (V.erase i).powerset := inter_subset_right
  have g : B ⊆ (V.erase i).powerset := filter_subset ..
  have j := stable_face cl i (V.erase i)
  have f := base s.first cl r (V.erase i) (by have := card_erase_add_one u;omega)
  have p := across_pair (notMem_erase i V) a g j
  rw [insert_erase u] at p
  have z := scores s a g j b.le t
  have d := force12 z f p
  have v := force14 z f p
  unfold MinimumShadow.surplus at d v
  rw [eq,stack_size (notMem_erase i V) a g,Nat.cast_add,mass_stack (notMem_erase i V) a g,
    ← card_erase_add_one u,Nat.cast_succ,pow_succ']
  exact ⟨fun e => d (by linarith only [e]),fun e => v (by linarith only [e])⟩


theorem region (s : Inputs α) (cl : Joined P) (r : Reduces P) (V : Finset α)
    (k : 7 ≤ #V) :
    Bounds (2^#V) #(P ∩ V.powerset)
      ((#V:ℝ)*#(P ∩ V.powerset)-2*AverageGap.mass (P ∩ V.powerset)) := by
  obtain ⟨i,u,b,t⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  let A := P ∩ (V.erase i).powerset
  let B := face₁ i (V.erase i) P
  have a : A ⊆ (V.erase i).powerset := inter_subset_right
  have g : B ⊆ (V.erase i).powerset := filter_subset ..
  have j := stable_face cl i (V.erase i)
  have f := lower s cl r (V.erase i) (by have := card_erase_add_one u;omega)
  have p := across_pair (notMem_erase i V) a g j
  have z := use_lower (scores s a g j b.le t) p f
  unfold MinimumShadow.surplus at z
  rw [eq,stack_size (notMem_erase i V) a g,Nat.cast_add,mass_stack (notMem_erase i V) a g,
    ← card_erase_add_one u,Nat.cast_succ,pow_succ']
  convert z using 1
  ring

lemma knot39 : 53/27 ≤ lg (39/10) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^53 ≤ (39/10)^27)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

lemma knot83 : 232/113 ≤ lg (83/20) := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^232 ≤ (83/20)^113)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

lemma knot5 : 65/28 ≤ lg 5 := by
  have h := log_le_log (by positivity) (by norm_num : (2:ℝ)^65 ≤ 5^28)
  rw [log_pow,log_pow] at h
  push_cast at h
  exact (le_div_iff₀ ln).mpr (by linarith only [h])

lemma continue_five {n : ℕ} {m w : ℝ} (d : Bounds (2^n) m ((n:ℝ)*m-2*w))
    (lo : 37/10*m ≤ 2^n) (hi : 2^n ≤ 5*m) :
    m*lg m+target*m < 2*w := by
  have p : 0 < m := by linarith only [hi,show (0:ℝ) < 2^n by positivity]
  rcases le_total (2^n) (39/10*m) with e|e
  · exact start_line p (by norm_num) (by norm_num) lo e knot37 knot39
      (by norm_num) (by norm_num) d.early
  rcases le_total (2^n) (83/20*m) with f|f
  · exact start_line p (by norm_num) (by norm_num) e f knot39 knot83
      (by norm_num) (by norm_num) d.main
  exact start_line p (by norm_num) (by norm_num) f hi knot83 knot5
    (by norm_num) (by norm_num) d.last

theorem one_fifth (s : Inputs α) (cl : Joined P) (r : Reduces P) (a : P ⊆ V.powerset)
    (k : 7 ≤ #V) (hi : (2:ℝ)^#V ≤ 5*#P) : target/2 < ClassAverage.gap P := by
  rcases le_total (2^#V) (37/10*(#P:ℝ)) with h|h
  · exact first_band s.first cl r a (by omega) h
  have f := region s cl r V k
  rw [inter_eq_left.mpr a] at f
  have v : 0 < (#P:ℝ) := by linarith only [hi,show (0:ℝ) < 2^#V by positivity]
  exact to_gap (by exact_mod_cast v) (continue_five f h hi)

end Frankl.DenseLimit
