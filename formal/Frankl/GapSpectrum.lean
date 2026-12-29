module

public import Frankl.TopInterval

/-!
# Quantitative loss between consecutive binary thirds
-/

@[expose] public section
namespace Frankl.SharpGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean DenseLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {N m a b u v s h w : ℝ}

def Between (j : ℕ) (N m L : ℝ) : Prop :=
  L+2*(m-step (j+1)*N) < 2/3*N ∨
  L+(step (j+2)*N-m) < 2/3*N

lemma glue (j : ℕ) (x : 3*a ≤ N) (y : 3*h ≤ N)
    (p : (s+4)*a-2*u < 2/3*N)
    (t : 5*b-(2*v-s*b) ≤ 2*h+step j*N ∨ 2*b-(2*v-s*b) ≤ (h-step (j+1)*N)/2) :
    Between j (2*N) (a+b) ((s+1+4)*(a+b)-2*(u+v+b)) := by
  rcases t with e|e
  · left
    rw [advance]
    linarith only [p,x,y,e]
  right
  rw [show j+2 = j+1+1 by rfl,advance (j+1)]
  linarith only [p,y,e]

theorem separate (cl : Joined P) (r : Reduces P) (a : P ⊆ V.powerset) (s : 6 ≤ #V) (j : ℕ) :
    Between j (2^#V) #P (((#V:ℝ)+4)*#P-2*AverageGap.mass P) := by
  obtain ⟨i,u,b,_⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u,inter_eq_left.mpr a] at eq
  let A := P ∩ (V.erase i).powerset
  let B := face₁ i (V.erase i) P
  have p : A ⊆ (V.erase i).powerset := inter_subset_right
  have g : B ⊆ (V.erase i).powerset := filter_subset ..
  obtain ⟨l,h⟩ := four cl r (V.erase i) (by have := card_erase_add_one u;omega)
  have f := dichotomy g (stable_face cl i _) b.le j
  unfold MinimumShadow.surplus at f
  rw [eq,stack_size (notMem_erase i V) p g,Nat.cast_add,mass_stack (notMem_erase i V) p g,
    ← card_erase_add_one u,Nat.cast_succ,pow_succ']
  exact glue j l (by exact_mod_cast b.le) (by linarith only [h]) f

theorem loss (cl : Joined P) (r : Reduces P) (a : P ⊆ V.powerset) (s : 6 ≤ #V) (k : ℕ) :
    let N : ℝ := 2^#V
    let m : ℝ := #P
    ((#V:ℝ)+4)*m-2*AverageGap.mass P +
      min (2*(m-density k*N)) (density (k+1)*N-m) < 2/3*N := by
  have q := separate cl r a s (k+1)
  unfold Between at q
  rw [show k+1+1=k+2 by rfl,reaches k,reaches (k+1)] at q
  dsimp only
  rw [add_min,min_lt_iff]
  exact q


end Frankl.SharpGap
