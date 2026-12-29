module

public import Frankl.BlockBase
public import Frankl.QuarterMinima

/-!
# The exact internal mean gap without a density hypothesis
-/

@[expose] public section
namespace Frankl.SmallBlocks
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


theorem step (rule : SignedGap.Inputs α) (cl : Joined A) (red : Reduces A)
    (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (j : Stable A B) (small : 3*#(cone V B) ≤ 2^#V) (d : Controls V A B)
    (hi : 13 ≤ #A+#B) (low : 39/5*((#A:ℝ)+#B) ≤ 2*2^#V)
    (ih : 10 ≤ #A → (#A:ℝ)*lg #A+DenseLimit.target*#A < 2*AverageGap.mass A) :
    ((#A:ℝ)+#B)*lg (#A+#B)+DenseLimit.target*(#A+#B) <
      2*(AverageGap.mass A+AverageGap.mass B+#B) := by
  rcases le_or_gt #A 9 with y|y
  · exact after_nine cl red y (by exact_mod_cast hi) (split_few rule a p j small d y hi low)
  have e := on_tail rule a p j small d low
  linarith only [ih y,e,mul_le_mul_of_nonneg_right target_upper.le
    (show 0 ≤ (#B:ℝ) by positivity)]

theorem by_dimension (rule : Data α) (cl : Joined P) (r : Reduces P) (V : Finset α)
    (m : 10 ≤ #(P ∩ V.powerset)) :
    (#(P ∩ V.powerset):ℝ)*lg #(P ∩ V.powerset)+DenseLimit.target*#(P ∩ V.powerset) <
      2*AverageGap.mass (P ∩ V.powerset) := by
  have k := counts cl r V m
  rcases le_or_gt #(P ∩ V.powerset) 12 with s|s
  · exact first_counts (closed_part cl _) (downward r inter_subset_left) m s
  rcases le_total (2^#V) (39/5*(#(P ∩ V.powerset):ℝ)) with y|y
  · exact intermediate rule (closed_part cl _) (downward r inter_subset_left)
      inter_subset_right m y
  obtain ⟨i,h,b,z⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have ih := by_dimension rule cl r (V.erase i)
  have e := stack_identity P (notMem_erase i V)
  rw [insert_erase h] at e
  have a : P ∩ (V.erase i).powerset ⊆ (V.erase i).powerset := inter_subset_right
  have p : face₁ i (V.erase i) P ⊆ (V.erase i).powerset := filter_subset ..
  rw [e,stack_size (notMem_erase i V) a p] at y s ⊢
  rw [Nat.cast_add,← card_erase_add_one h,pow_succ'] at y
  rw [Nat.cast_add,mass_stack (notMem_erase i V) a p]
  exact step rule.sparse (closed_part cl _) (downward r inter_subset_left)
    a p (stable_face cl i _) b.le z s y ih
termination_by #V
decreasing_by exact card_erase_lt_of_mem h

theorem internal (rule : Data α) (cl : Joined P) (r : Reduces P) (m : 10 ≤ #P) :
    (#P:ℝ)*lg #P+DenseLimit.target*#P < 2*AverageGap.mass P := by
  have h : P ⊆ (P.biUnion id).powerset := fun X x =>
    mem_powerset.mpr fun _ y => mem_biUnion.mpr ⟨X,x,y⟩
  have s := by_dimension rule cl r (P.biUnion id)
  rw [inter_eq_left.mpr h] at s
  exact s m

theorem internal_integer (rule : Data α) (cl : Joined P) (r : Reduces P) (m : 10 ≤ #P) :
    (16*#P)^(15*#P)*2^(28*#P) < 5^(15*#P)*2^(30*(∑ X ∈ P, #X)) := by
  apply (DenseLimit.compare (by omega)).mp
  rw [CountAll.whole_weight]
  exact internal rule cl r m

def values (m : ℕ) : Set ℝ :=
  {z | ∃ P : CubeFamily ℕ, Joined P ∧ Reduces P ∧ 10 ≤ #P ∧
    m ≤ #P ∧ ClassAverage.gap P = z}

theorem internal_glb (rule : Data ℕ) (m : ℕ) :
    IsGLB (values m) (DenseLimit.target/2) := by
  constructor
  · rintro _ ⟨P,c,r,p,_,rfl⟩
    exact (to_gap (by omega) (internal rule c r p)).le
  intro x g
  apply (fifth_glb rule.dense m).2
  rintro _ ⟨V,P,_,c,r,p,_,u,rfl⟩
  exact g ⟨P,c,r,p,u,rfl⟩

theorem internal_infimum (rule : Data ℕ) (m : ℕ) :
    sInf (values m) = 14/15+lg (16/5)/2 := by
  rw [(internal_glb rule m).sInf_eq,DenseLimit.target]
  ring

theorem unattained (rule : Data ℕ) (m : ℕ) :
    sInf (values m) ∉ values m := by
  rintro ⟨P,c,r,p,_,t⟩
  rw [(internal_glb rule m).sInf_eq] at t
  exact (to_gap (by omega) (internal rule c r p)).ne t.symm

theorem cutoff :
    ∃ P : CubeFamily (Fin 5), Joined P ∧ Reduces P ∧ #P=9 ∧
      ClassAverage.gap P < DenseLimit.target/2 := by
  obtain ⟨_,_,c,_,_,n,_,_,w⟩ := QuarterMean.examples
  refine ⟨QuarterMean.nine,c,witness_reduces,n,?_⟩
  have t : 5/3 ≤ lg (16/5) :=
    power_lower 16 5 5 3 (by norm_num) (by decide) (by decide) (by decide)
  unfold ClassAverage.gap DenseLimit.target
  rw [← CountAll.whole_weight,n,w]
  push_cast
  linarith only [t,QuarterMean.comparison.2]


end Frankl.SmallBlocks
