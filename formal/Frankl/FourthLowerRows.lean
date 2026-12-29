module

public import Frankl.FourthGeometry

/-!
# Normalized subset bounds from the rows missing the tested direction
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {D R : CubeFamily α} {F G : α → CubeFamily α}

structure Lower (V : Finset α) (A : CubeFamily α) (F : α → CubeFamily α)
    : Prop extends Envelope V A F where
  fit : ∀ i ∈ V, F i ⊆ V.powerset
  sparse : ∀ S ⊆ V, 1 ≤ #S → #S ≤ 4 →
    (2:ℝ)^#S * #(rows S A 0) ≤ (2:ℝ)^#V/4

lemma zero_slice (A : CubeFamily α) (j : α) (S : Finset α) :
    rows S (withoutCol A j) 0 = rows (insert j S) A 0 := by
  ext X
  by_cases b : j ∈ X
  · simp [rows,withoutCol,b,insert_inter_of_mem b]
  simp [rows,withoutCol,b,insert_inter_of_notMem b]

lemma Lower.room (p : Lower V A F) (hi : i ∈ V) :
    -((2:ℝ)^#V/2) ≤ loss A F i := by
  have q : (#(F i):ℝ) ≤ #(col V.powerset i) := by
    norm_cast
    exact card_le_card fun X x => mem_filter.mpr ⟨p.fit i hi x,p.atCol i hi X x⟩
  have b : (#(col A i):ℝ) ≤ #A := Nat.cast_le.mpr (card_le_card (filter_subset ..))
  rw [full_col hi] at q
  unfold loss
  linarith only [q,b]

lemma Lower.series (p : Lower V A F) :
    Series V (fun i => loss A F i/2^#V) 4 (1/4-level V A) := by
  intro S w l u
  have m : (0:ℝ) < 2^#V := by positivity
  rw [← sum_div,level]
  field_simp
  linarith only [loss_bound (p.restrict w) l u (p.sparse S w l u)]

lemma Lower.small (p : Lower V A F) (hj : j ∈ V) (w : S ⊆ V.erase j)
    (u : #S ≤ 3) :
    (2:ℝ)^#S * #(rows S (withoutCol A j) 0) ≤ (2:ℝ)^#V/4/2 := by
  have t : j ∉ S := fun v => notMem_erase j V (w v)
  have r := p.sparse (insert j S) (insert_subset_iff.mpr ⟨hj,w.trans (erase_subset ..)⟩)
    (by rw [card_insert_of_notMem t];omega) (by rw [card_insert_of_notMem t];omega)
  rw [zero_slice A j S]
  rw [card_insert_of_notMem t,pow_succ] at r
  linarith only [r]



theorem Lower.sliced (p : Lower V A F) (hj : j ∈ V) (D : CubeFamily α)
    (t : ℝ) (v : t ≤ loss A F j/2^#V) :
    Series (V.erase j) (fun i => reduced A F D i/2^#V -
      ((level V D-direction V D j)/2-t)) 3 (1/4-level V A-t) := by
  intro S w l u
  have m : (0:ℝ) < 2^#V := by positivity
  have a := restricted_bound p.toEnvelope hj w l (by omega)
    ((le_div_iff₀ m).mp v) (p.small hj w u) D
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mark_without] at a
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,level,level,direction]
  field_simp
  linarith only [a]


end Frankl.QuarterFC
