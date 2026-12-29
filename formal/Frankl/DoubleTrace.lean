module

public import Frankl.TraceLines

/-!
# The loss of at most two incidences from each row on the third face
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma one_loss (a : A ⊆ C) (v : A ⊆ V.powerset) (i : α) :
    trace C (insert i V) ≤ trace C V + ((#C:ℝ)-#A) := by
  let f := fun X : Finset α => (#(X ∩ insert i V):ℝ)-#(X ∩ V)
  have g : (∑ X ∈ A, f X) = 0 := by
    refine sum_eq_zero (fun X h => ?_)
    have t := mem_powerset.mp (v h)
    unfold f
    rw [inter_eq_left.mpr (t.trans (subset_insert ..)),inter_eq_left.mpr t,sub_self]
  have z : (∑ X ∈ C \ A, f X) ≤ ∑ _X ∈ C \ A, (1:ℝ) := by
    apply sum_le_sum
    intro X _
    have s : X ∩ insert i V ⊆ insert i (X ∩ V) := by
      intro j d
      obtain ⟨d,e⟩ := mem_inter.mp d
      rcases mem_insert.mp e with h|h
      · exact mem_insert.mpr (.inl h)
      exact mem_insert.mpr (.inr (mem_inter.mpr ⟨d,h⟩))
    have y : (#(X ∩ insert i V):ℝ) ≤ #(X ∩ V)+1 := by
      exact_mod_cast (card_le_card s).trans (card_insert_le ..)
    unfold f
    linarith only [y]
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset a,Nat.cast_sub (card_le_card a)] at z
  have r : trace C (insert i V)-trace C V = ∑ X ∈ C, f X := by
    unfold trace f
    rw [sum_sub_distrib]
  rw [← sum_sdiff a,g,add_zero] at r
  linarith only [z,r]

lemma two_loss (a : A ⊆ C) (v : A ⊆ V.powerset)
    (b : B = P ∩ (insert i V).powerset)
    (c : C = P ∩ (insert j (insert i V)).powerset) :
    AverageGap.mass C - ((#C:ℝ)-#B) - (#C-#A) ≤ trace C V := by
  have h : AverageGap.mass C - ((#C:ℝ)-#B) ≤ trace C (insert i V) :=
    trace_difference b c
  linarith only [one_loss a v i,h]

variable {k : ℕ} {l r h M d : ℝ}

/-- The same comparison works for two choices of the reference columns. -/
def Award (m N x z loss c g r : ℝ) : Prop :=
  ∀ {L U p q s t : ℝ}, Flat L U p q s t → L*m ≤ x → x ≤ U*m →
    g ≤ c+(4-r)*(m-z)-(4*z-c+(p*x+q*z+s*N+t*m)-loss)/5

lemma raw_comparison (f : SignedGap.Inputs α) (s : Speed l r h) (st : Strict P)
    (chain : Carries P C (k+2)) (rate : 2*l*#P ≤ 2^(k+2+1))
    (a : A ⊆ C) (v : A ⊆ V.powerset) (x : 0 < (#A:ℝ))
    (cost : AverageGap.mass C-M ≤ trace C V) (dim : (#V:ℝ) = k+d) :
    deficit P ≤ deficit C+(4-r)*((#P:ℝ)-#C)-
      (4*#C-deficit C+terms #P (2^k) #A #C-(2*M+d*#P))/5 := by
  have w : 0 ≤ 2*l := by linarith only [s.bounds.1]
  have nz : A.Nonempty := card_pos.mp (by exact_mod_cast x)
  have z := chain a v (fun _ => nz) w rate (by norm_num) (s.boost f)
  have g := initial st A V
  unfold potential at z
  unfold deficit SignedGap.gap terms
  rw [log_dyadic]
  unfold SignedGap.gap account J at z
  unfold account J at g
  rw [dim] at g
  linarith only [g,z,cost]

lemma award (f : SignedGap.Inputs α) (s : Speed l r h) (st : Strict P)
    (chain : Carries P C (k+2)) (rate : 2*l*#P ≤ 2^(k+2+1)) (m : 0 < (#P:ℝ))
    (a : A ⊆ C) (v : A ⊆ V.powerset)
    (cost : AverageGap.mass C-M ≤ trace C V) (dim : (#V:ℝ) = k+d) :
    Award #P (2^k) #A #C (2*M+d*#P) (deficit C) (deficit P) r := by
  intro L U p q s₀ t g b c
  obtain ⟨x,y⟩ := g (N:=2^k) (z:=#C) m (by positivity) (by exact_mod_cast card_le_card a) b c
  linarith only [y,raw_comparison f s st chain rate a v x cost dim]



lemma ordinary (f : SignedGap.Inputs α) (s : Speed l r h)
    (chain : Carries P C (k+2)) (rate : 2*l*#P ≤ 2^(k+2+1)) :
    deficit P ≤ deficit C+(4-h)*((#P:ℝ)-#C) := by
  have w : 0 ≤ 2*l := by linarith only [s.bounds.1]
  have z := chain (A:=∅) (V:=∅) (empty_subset _) (empty_subset _)
    (fun u => (lt_irrefl _ u).elim) w rate le_rfl (of_rate (s.base f))
  unfold deficit
  unfold potential at z
  linarith only [z]


end Frankl.WeightedGap
