module

public import Frankl.PairRates

/-!
# Three bounds on the change of the normalized excess at one column
-/

@[expose] public section
namespace Frankl.AdjacentGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def deficit (P : CubeFamily α) : ℝ := 4*#P-SignedGap.gap P

/-- The first parameter counts the points of the smaller cube. The next
two parameters are row counts, the last two are the corresponding deficits. -/
structure Change (N x y u v : ℝ) : Prop where
  pos : 0 < N
  small : 0 ≤ x
  ordered : x ≤ y
  curve : v-u ≤ (y-x)/2+y*lg (y/N)-x*lg (x/N)+3/100*N
  early : 8*y ≤ 2*N → v-u ≤ 13/100*(y-x)+37/500*x
  late : 16*y ≤ 2*N → v ≤ u
  step : ∀ {l r w : ℝ}, Threshold l r w → l*y ≤ N → v-u ≤ (4-r)*(y-x)

variable {x y z u v t N m : ℝ}

lemma normalize (n : ℕ) (x : ℝ) : x*lg (x/2^n) = x*lg x-n*x := by
  by_cases e : x=0
  · simp only [e,zero_mul,mul_zero,sub_zero]
  have s : lg (x/2^n) = lg x-lg (2^n) := by
    rw [lg,log_div e (by positivity),sub_div]
    rfl
  rw [s,log_dyadic]
  ring

theorem change_stack (f : Inputs α) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (j : Stable A B) (s : 3*#(cone V B) ≤ 2^#V)
    (c : Controls V A B) (outside : i ∉ V) :
    Change (2^#V) #A #(stack i A B) (deficit A) (deficit (stack i A B)) := by
  unfold deficit SignedGap.gap
  rw [stack_size outside a b,Nat.cast_add,mass_stack outside a b]
  have t := (f.earlier.plain V A B a b j s c).base
  unfold MinimumShadow.surplus at t
  refine ⟨by positivity,by positivity,by simp,?_,?_,?_,?_⟩
  · rw [normalize,normalize]
    linarith only [t]
  · intro m
    linarith only [f.rates.case0 a b j s c m]
  · intro m
    linarith only [f.rates.far a b j s c m]
  intro l r w g m
  linarith only [increment f g a b j s c (by linarith only [m])]

theorem column_step (f : Inputs α) (cl : Joined P) (h : Strict P) (m : 0 < #V) :
    ∃ W : Finset α, ∃ i : α, V = insert i W ∧ #W+1 = #V ∧
      Change (2^#W) #(P ∩ W.powerset) #(P ∩ V.powerset)
        (deficit (P ∩ W.powerset)) (deficit (P ∩ V.powerset)) := by
  have red : Reduces P := fun _ => fails_stop cl h
  obtain ⟨i,g,b,j⟩ := minimum red (card_pos.mp m : V.Nonempty)
  refine ⟨V.erase i,i,(insert_erase g).symm,card_erase_add_one g,?_⟩
  have t := stack_identity P (notMem_erase i V)
  rw [insert_erase g] at t
  rw [t]
  exact change_stack f inter_subset_right (filter_subset ..) (stable_face cl i _) b.le j
    (notMem_erase i V)


end Frankl.AdjacentGap
