module

public import Frankl.SixRows

/-!
# Two affine bounds from five local estimates
-/

@[expose] public section
namespace Frankl.SharpMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Scores on the upper face. The shadow size h and cube size N are counts. -/
structure Charges (N h b T : ℝ) : Prop where
  high : 5/2*b-T ≤ 19/100*N
  base : 3/2*b-T ≤ 3/100*N
  one : N ≤ 6*h → 5*h ≤ N → 3/2*b-T ≤ 21/1000*N
  two : N ≤ 5*h → 9*h ≤ 2*N → 3/2*b-T ≤ 51/2000*N
  three : 2*N ≤ 9*h → 17*h ≤ 4*N → 3/2*b-T ≤ 57/2000*N

/-- Hypothesis isolated for independent verification by the layer certificates. -/
def FaceRule (α : Type*) [DecidableEq α] : Prop :=
  ∀ (V : Finset α) (A B : CubeFamily α), A ⊆ V.powerset → B ⊆ V.powerset →
    Stable A B → 3*#(cone V B) ≤ 2^#V → Controls V A B →
    Charges (2^#V) #(cone V B) #B (surplus V B)

variable {n a b x y : ℕ} {h : ℝ}

structure Lines (n : ℕ) (m w : ℝ) : Prop where
  up : (n+7/2:ℝ)*m-2*w ≤ 307/600*2^n
  low : (n+5/2:ℝ)*m-2*w ≤ 13/48*2^n

lemma four_half (s : 5 ≤ n) (d : Discrete n a x) :
    ((n:ℝ)+9/2)*a-2*x ≤ 5/6*2^n := by
  rcases le_or_gt n 6 with e|e
  · have c := d.count
    have t := d.four
    have q : 6*((2*n+9)*a) ≤ 24*x+10*2^n := by
      rcases (show n=5 ∨ n=6 by omega) with rfl|rfl <;>
        norm_num [LevelGap.bounds,nextBounds,clip] at * <;> omega
    have z : (6:ℝ)*((2*n+9)*a) ≤ 24*x+10*2^n := by exact_mod_cast q
    linarith only [z]
  have c := table d e
  linarith only [c.four,c.card]

lemma first_step (d : Discrete 5 a x)
    (f : Charges (2^5) h b (2*y-5*b)) :
    (5+7/2:ℝ)*a-2*x+(3/2*b-(2*y-5*b)) ≤ 13/48*2^6 := by
  have c : (8:ℝ)*a ≤ 2*x+12 := by
    exact_mod_cast (show 8*a ≤ 2*x+12 from d.three)
  have t : (9:ℝ)*a ≤ 2*x+21 := by
    exact_mod_cast (show 9*a ≤ 2*x+21 from d.four)
  have p : 13*b ≤ 4*y+1 := by
    have h : 100*(13*b) ≤ 100*(4*y)+192 := by exact_mod_cast
      (show (100:ℝ)*(13*b) ≤ 100*(4*y)+192 by linarith only [f.base])
    omega
  have z : (13:ℝ)*b ≤ 4*y+1 := by exact_mod_cast p
  linarith only [c,t,z]

lemma lines_step (s : 5 ≤ n) (d : Discrete n a x)
    (f : Charges (2^n) h b (2*y-(n:ℝ)*b))
    (ih : 6 ≤ n → Lines n a x) : Lines (n+1) ((a:ℝ)+b) ((x:ℝ)+y+b) := by
  constructor
  · rw [Nat.cast_succ,pow_succ]
    linarith only [four_half s d,f.high]
  rcases s.eq_or_lt with e|e
  · subst n
    have p := first_step d f
    push_cast
    linarith only [p]
  rw [Nat.cast_succ,pow_succ]
  linarith only [(ih e).up,f.base]

theorem lines (rule : FaceRule α) (cl : Joined P) (r : Reduces P)
    (V : Finset α) (s : 6 ≤ #V) :
    Lines #V #(P ∩ V.powerset) (AverageGap.mass (P ∩ V.powerset)) := by
  obtain ⟨i,u,b,t⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have ih := lines rule cl r (V.erase i)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  let A := P ∩ (V.erase i).powerset
  let B := face₁ i (V.erase i) P
  have a : A ⊆ (V.erase i).powerset := inter_subset_right
  have g : B ⊆ (V.erase i).powerset := filter_subset ..
  have f := rule _ _ _ a g (stable_face cl i _) b.le t
  unfold MinimumShadow.surplus at f
  rw [← CountAll.whole_weight] at ih f
  rw [eq,stack_size (notMem_erase i V) a g,Nat.cast_add,mass_stack (notMem_erase i V) a g,
    ← card_erase_add_one u,← CountAll.whole_weight,← CountAll.whole_weight]
  exact lines_step (by have := card_erase_add_one u; omega) (discrete cl r _) f ih
termination_by #V
decreasing_by exact card_erase_lt_of_mem u

end Frankl.SharpMean
