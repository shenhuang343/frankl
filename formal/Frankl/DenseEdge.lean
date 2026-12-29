module

public import Frankl.TenthScore

/-!
# A strict supporting line at reciprocal density sixteen fifths
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- The remaining estimate is needed only on the part with few singleton classes. -/
def SmallFirst (α : Type*) [DecidableEq α] : Prop :=
  ∀ (V : Finset α) (A B : CubeFamily α), A ⊆ V.powerset → B ⊆ V.powerset →
    Stable A B → 3*#(cone V B) ≤ 2^#V → Controls V A B →
    9*#(FullRows.inside V B) ≤ 2^#V →
      11/5*(#B:ℝ) - surplus V B ≤ 1/10*2^#V

theorem tenth (rule : SmallFirst α) (a : A ⊆ V.powerset) (p : B ⊆ V.powerset)
    (h : Stable A B) (s : 3*#(cone V B) ≤ 2^#V) (d : Controls V A B) :
    11/5*(#B:ℝ) - surplus V B ≤ 1/10*2^#V := by
  rcases le_total (9*#(FullRows.inside V B)) (2^#V) with f|f
  · exact rule V A B a p h s d f
  exact tenth_large p h s f

variable {n m w x : ℕ}

lemma third_inexact (n : ℕ) : ¬ (3:ℕ) ∣ 2^n :=
  fun d => (show ¬ (3:ℕ) ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow d)

lemma strict_four (s : 5 ≤ n) (d : Discrete n m w) (u : FullRows.Bound (2^n) m x) :
    3*(m:ℝ) ≤ 2^n ∧ (n:ℝ)*m-2*w+4*m < 2/3*2^n := by
  refine ⟨by exact_mod_cast u.third,?_⟩
  refine lt_of_le_of_ne (wide_start s d u).four ?_
  intro t
  have e : (3:ℝ)*((n+4)*m) = 2^(n+1) + 3*(2*w) := by
    rw [pow_succ]
    linarith only [t]
  have z : 3*((n+4)*m) = 2^(n+1)+3*(2*w) := by exact_mod_cast e
  apply third_inexact (n+1)
  exact (Nat.dvd_add_iff_left (dvd_mul_right 3 (2*w))).mpr
    (z ▸ dvd_mul_right 3 ((n+4)*m))

theorem four (cl : Joined P) (r : Reduces P) (V : Finset α) (s : 5 ≤ #V) :
    3*(#(P ∩ V.powerset):ℝ) ≤ 2^#V ∧
      (#V:ℝ)*#(P ∩ V.powerset)-2*AverageGap.mass (P ∩ V.powerset)+4*#(P ∩ V.powerset)
      < 2/3*2^#V := by
  have u := FullRows.bound (closed_part cl V) (downward r inter_subset_left)
    (show P ∩ V.powerset ⊆ V.powerset from inter_subset_right) (by omega)
  rw [← CountAll.whole_weight]
  exact strict_four s (discrete cl r V) u


theorem support (rule : SmallFirst α) (cl : Joined P) (r : Reduces P) (V : Finset α)
    (s : 6 ≤ #V) :
    (#V:ℝ)*#(P ∩ V.powerset)-2*AverageGap.mass (P ∩ V.powerset)
      +16/5*#(P ∩ V.powerset) < 5/12*2^#V := by
  obtain ⟨i,u,b,t⟩ := minimum r (card_pos.mp (by omega) : V.Nonempty)
  have eq := stack_identity P (notMem_erase i V)
  rw [insert_erase u] at eq
  let A := P ∩ (V.erase i).powerset
  let B := face₁ i (V.erase i) P
  have a : A ⊆ (V.erase i).powerset := inter_subset_right
  have g : B ⊆ (V.erase i).powerset := filter_subset ..
  obtain ⟨p,q⟩ := four cl r (V.erase i) (by have := card_erase_add_one u;omega)
  have v := tenth rule a g (stable_face cl i _) b.le t
  unfold MinimumShadow.surplus at v
  rw [eq,stack_size (notMem_erase i V) a g,Nat.cast_add,mass_stack (notMem_erase i V) a g,
    ← card_erase_add_one u,Nat.cast_succ,pow_succ]
  linarith only [p,q,v]

end Frankl.DenseLimit
