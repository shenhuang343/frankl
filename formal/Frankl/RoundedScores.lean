module

public import Frankl.IntegerScores

/-!
# Uniform linear inequalities from the eighth dimension on
-/

@[expose] public section
namespace Frankl.CountAll
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Truncation WeakBias

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

def Tight (n : ℕ) :=
  3*(bounds n).count ≤ 2^n ∧ 3*(bounds n).four ≤ 2*2^n ∧
  72*(bounds n).three ≤ 29*2^n ∧ 18000*(bounds n).two ≤ 4039*2^n ∧
  4500*(bounds n).one ≤ 533*2^n ∧ 144000*(bounds n).zero ≤ 8903*2^n

theorem tight {n : ℕ} (large : 8 ≤ n) : Tight n := by
  induction n, large using Nat.le_induction with
  | base => unfold Tight; decide
  | succ k _ ih =>
    unfold Tight at *
    rw [bounds,pow_succ]
    simp only [nextBounds]
    omega

variable {n m u : ℕ}

theorem as_table (d : Discrete n m u) (large : 8 ≤ n) :
    Table (2^n) n m u := by
  have ⟨a,b,c,e,f,g⟩ := tight large
  have ⟨p,q,r,s,t,v⟩ := d
  have h1 : 3*(n+4)*m ≤ 6*u+2*2^n := by rw [mul_assoc];omega
  have h2 : 72*((n+3)*m) ≤ 144*u+29*2^n := by omega
  have h3 : 18000*((n+2)*m) ≤ 36000*u+4039*2^n := by omega
  have h4 : 4500*((n+1)*m) ≤ 9000*u+533*2^n := by omega
  have h5 : 144000*(n*m) ≤ 288000*u+8903*2^n := by omega
  constructor
  · exact_mod_cast (show 3*m ≤ 2^n by omega)
  · have : 3*((n:ℝ)+4)*m ≤ 6*u+2*2^n := by exact_mod_cast h1
    linarith only [this]
  · have : 72*(((n:ℝ)+3)*m) ≤ 144*u+29*2^n := by exact_mod_cast h2
    linarith only [this]
  · have : 18000*(((n:ℝ)+2)*m) ≤ 36000*u+4039*2^n := by exact_mod_cast h3
    linarith only [this]
  · have : 4500*(((n:ℝ)+1)*m) ≤ 9000*u+533*2^n := by exact_mod_cast h4
    linarith only [this]
  have : 144000*((n:ℝ)*m) ≤ 288000*u+8903*2^n := by exact_mod_cast h5
  linarith only [this]

lemma tiny (h : n ≤ 4) : (bounds n).count ≤ 4 := by
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide

lemma low_dimensions (d : Discrete n m u) (small : n ≤ 7) (size : 7 ≤ m) :
    m ≤ 40 ∧ 8*m ≤ 2*u+15 ∧ 9*m ≤ 2*u+27 ∧ 10*m ≤ 2*u+48 := by
  have lo : 5 ≤ n := by
    by_contra! t
    have g := d.count.trans (tiny (by omega))
    omega
  obtain ⟨a,b,c,e,f,g⟩ := d
  rcases (show n=5 ∨ n=6 ∨ n=7 by omega) with rfl|rfl|rfl <;>
    norm_num [bounds,nextBounds] at * <;> omega

end Frankl.CountAll
