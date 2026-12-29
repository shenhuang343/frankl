module

public import Frankl.DoubleTrace

/-!
# A common system of inequalities for three nested sets of columns
-/

@[expose] public section
namespace Frankl.WeightedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean SignedGap AdjacentGap DenseLimit SmallBlocks MeanStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {m N x y z a b c g : ℝ} {k : ℕ}

/-- Keep the deficits of the three faces and of the original family. -/
structure Frame (m N x y z a b c g : ℝ) : Prop where
  pos : 0 < m
  bot : 7/4*m ≤ N
  top : N ≤ 7/2*m
  endZ : z ≤ m
  first : Change N x y a b
  second : Change (2*N) y z b c
  countX : x ≤ 9 ∨ 10 ≤ x
  countY : y ≤ 9 ∨ 10 ≤ y
  shortX : x ≤ 9 → 39*x ≤ 9*m ∧ a ≤ 23/195*m
  shortY : y ≤ 9 → 39*y ≤ 9*m ∧ b ≤ 23/195*m
  longX : 10 ≤ x → a ≤ 57/125*x
  longY : 10 ≤ y → b ≤ 57/125*y
  one : 10 ≤ x → ∀ {d D u v L : ℝ}, Line d D u v L → d*m ≤ N → N ≤ D*m →
    x+L*(y-x) < u*m+v*N
  two : 10 ≤ y → ∀ {d D u v L : ℝ}, Line d D u v L → d*m ≤ 2*N → 2*N ≤ D*m →
    y+L*(z-y) < u*m+v*(2*N)
  rest : ∀ {l r h : ℝ}, Speed l r h → l*m ≤ 4*N →
    g ≤ c+(4-h)*(m-z) ∧
    Award m N x z (2*((z-y)+(z-x))+0*m) c g r ∧
    Award m N y z (2*(z-y)+1*m) c g r

omit [DecidableEq α] in
lemma counts (A : CubeFamily α) : (#A:ℝ) ≤ 9 ∨ 10 ≤ (#A:ℝ) := by
  exact_mod_cast (show #A ≤ 9 ∨ 10 ≤ #A by omega)

lemma short_budget (cl : Joined P) (red : Reduces P) (m : 39 ≤ (#P:ℝ))
    (e : A = P ∩ V.powerset) (n : (#A:ℝ) ≤ 9) :
    39*(#A:ℝ) ≤ 9*#P ∧ deficit A ≤ 23/195*#P := by
  have b : deficit A ≤ 23/5 := by
    rw [e] at n ⊢
    exact short_limit (closed_part cl _) (downward red inter_subset_left) (by exact_mod_cast n)
  constructor <;> linarith only [m,n,b]

lemma long_budget (f : SmallBlocks.Data α) (cl : Joined P) (red : Reduces P)
    (e : A = P ∩ V.powerset) (n : 10 ≤ (#A:ℝ)) :
    deficit A ≤ 57/125*#A := by
  have b : (#A:ℝ)*lg #A + DenseLimit.target*#A < 2*AverageGap.mass A := by
    rw [e] at n ⊢
    exact SmallBlocks.internal f (closed_part cl _) (downward red inter_subset_left)
      (by exact_mod_cast n)
  have z : 344/205 ≤ lg (16/5) :=
    power_lower 16 5 344 205 (by norm_num) (by decide) (by decide) (by decide +kernel)
  unfold DenseLimit.target at b
  unfold deficit SignedGap.gap
  linarith only [b,n,mul_le_mul_of_nonneg_left z (show 0 ≤ (#A:ℝ) by positivity)]



lemma adjacent_subset (e : A = P ∩ V.powerset) (f : B = P ∩ (insert i V).powerset) :
    A ⊆ B := by
  rw [e,f]
  intro X x
  exact mem_inter.mpr ⟨(mem_inter.mp x).1,
    mem_powerset.mpr ((mem_powerset.mp (mem_inter.mp x).2).trans (subset_insert ..))⟩

theorem assemble (rule : SmallBlocks.Data α) (cl : Joined P) (st : Strict P)
    (m : 39 ≤ (#P:ℝ)) (lo : 7/4*(#P:ℝ) ≤ (2:ℝ)^k) (hi : (2:ℝ)^k ≤ 7/2*#P)
    (w : W = insert i V) (u : U = insert j W) (n : #V = k) (d : #W = k+1)
    (e : A = P ∩ V.powerset) (f : B = P ∩ W.powerset) (t : C = P ∩ U.powerset)
    (s₁ : Change (2^k) #A #B (deficit A) (deficit B))
    (s₂ : Change (2*2^k) #B #C (deficit B) (deficit C))
    (chain : Carries P C (k+2)) :
    Frame #P (2^k) #A #B #C (deficit A) (deficit B) (deficit C) (deficit P) := by
  have red : Reduces P := fun _ => fails_stop cl st
  have pos : 0 < (#P:ℝ) := by linarith only [m]
  have f₁ : B = P ∩ (insert i V).powerset := by rw [← w,f]
  have f₂ : C = P ∩ (insert j W).powerset := by rw [← u,t]
  have a := adjacent_subset e f₁
  have b := adjacent_subset f f₂
  have z : (#C:ℝ) ≤ #P := by exact_mod_cast card_le_card (show C ⊆ P from t ▸ inter_subset_left)
  refine ⟨pos,lo,hi,z,s₁,s₂,counts A,counts B,short_budget cl red m e,short_budget cl red m f,
    long_budget rule cl red e,long_budget rule cl red f,?_,?_,?_⟩
  · intro x d₁ d₂ v₁ v₂ h line l r
    have p : 10 ≤ #A := by exact_mod_cast x
    rw [← n] at l r ⊢
    exact line.counts rule.sparse.earlier cl st e f₁ (card_pos.mp (by omega))
      (p.trans (card_le_card a)) l r
  · intro y d₁ d₂ v₁ v₂ h line l r
    have p : 10 ≤ #B := by exact_mod_cast y
    have eq : (2:ℝ)^#W = 2*2^k := by rw [d,pow_succ']
    rw [← eq] at l r ⊢
    exact line.counts rule.sparse.earlier cl st f f₂ (card_pos.mp (by omega))
      (p.trans (card_le_card b)) l r
  intro l r h speed low
  have rate : 2*l*#P ≤ (2:ℝ)^(k+2+1) := by
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [low]
  refine ⟨ordinary rule.sparse speed chain rate,?_,?_⟩
  · have sub : A ⊆ V.powerset := e ▸ inter_subset_right
    have q := two_loss (a.trans b) sub f₁ (by rw [← w,f₂] : C = P ∩ (insert j (insert i V)).powerset)
    rw [sub_sub] at q
    intro L R p w v u e₁ lo₁ hi₁
    exact award (d:=0) rule.sparse speed st chain rate pos (a.trans b) sub q
      (by rw [n,add_zero]) e₁ lo₁ hi₁
  · have sub : B ⊆ W.powerset := f ▸ inter_subset_right
    intro L R p w v u e₁ lo₁ hi₁
    exact award (d:=1) rule.sparse speed st chain rate pos b sub (trace_difference f f₂)
      (by rw [d];push_cast;rfl) e₁ lo₁ hi₁


end Frankl.WeightedGap
