module

public import Frankl.WeightStart

/-!
# A trace potential with a fixed reference family
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def J (x : ℝ) := x*lg x

noncomputable def trace (P : CubeFamily α) (V : Finset α) :=
  ∑ X ∈ P, (#(X ∩ V):ℝ)

noncomputable def account (A : CubeFamily α) (V : Finset α) (P : CubeFamily α) :=
  2*trace P V + J #P - 2*#P*lg #A

noncomputable def potential (t : ℝ) (A : CubeFamily α) (V : Finset α) (P : CubeFamily α) :=
  SignedGap.gap P + t*account A V P

/-- The entropy of a split is charged with coefficient t. -/
def Boost (α : Type*) [DecidableEq α] (L r t : ℝ) : Prop :=
  ∀ {V : Finset α} {A B : CubeFamily α}, A ⊆ V.powerset → B ⊆ V.powerset →
    Stable A B → 3*#(cone V B) ≤ 2^#V → Controls V A B →
    L*((#A:ℝ)+#B) ≤ 2*2^#V →
    (1-t)*(J (#A+#B)-J #A)+t*J #B+r*#B ≤ 2*(AverageGap.mass B+#B)

variable {L r t : ℝ}

lemma of_rate (e : Rate α L r 0) : Boost α L r 0 := by
  intro V A B a b j s c l
  simpa only [zero_mul,sub_zero,add_zero,one_mul,J] using e a b j s c l

lemma Boost.mono {D : ℝ} (e : Boost α L r t) (h : L ≤ D) : Boost α D r t := by
  intro V A B a b j s c l
  exact e a b j s c ((mul_le_mul_of_nonneg_right h (by positivity)).trans l)

lemma gain (c : Joined P) (a : A ⊆ P) (v : A ⊆ V.powerset)
    (f : H = P ∩ W.powerset) (p : A.Nonempty) :
    account A V H + J #P - J #H - J (#P-#H) ≤ account A V P := by
  have s : H ⊆ P := f ▸ inter_subset_left
  let g := fun X : Finset α => 2*(#X:ℝ)-(2*lg #A-lg (#P-#H))
  have y : (#(P \ H):ℝ) = (#P:ℝ)-#H := by
    rw [card_sdiff_of_subset s,Nat.cast_sub (card_le_card s)]
  have l (Z : Finset α) : (#(fibre (P \ H) V Z):ℝ) ≤ (#P:ℝ)-#H := by
    rw [← y]
    exact_mod_cast card_image_le.trans (card_le_card (filter_subset ..))
  have u : 0 ≤ ∑ X ∈ P \ H, g (X ∩ V) := by
    rw [← SingleFace.trace_sum]
    exact sum_nonneg fun Z _ => trace_bound v fibre_internal (outer_stable c a v f Z) p (l Z)
  simp only [g,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,y] at u
  unfold account trace J
  rw [← sum_sdiff s]
  linarith only [u]

lemma initial (r : Strict P) (A : CubeFamily α) (V : Finset α) :
    account A V P ≤ #V*(#P:ℝ)+J #P-2*#P*lg #A := by
  unfold account trace
  linarith only [max_trace r V]

lemma adjacent (v : A = P ∩ V.powerset) (f : H = P ∩ (insert i V).powerset) :
    SignedGap.gap H + 2*((#H:ℝ)*(lg #H-lg #A)-(#H-#A)) ≤ account A V H := by
  unfold SignedGap.gap account trace J
  linarith only [trace_difference v f]


end Frankl.WeightedGap
