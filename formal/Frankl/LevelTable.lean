module

public import Frankl.EvenLimits

/-!
# From the discrete bounds to four linear bounds
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def Tight (n : ℕ) :=
  3*(bounds n).count ≤ 2^n ∧ 3*(bounds n).four ≤ 2*2^n ∧
  375*(bounds n).three ≤ 146*2^n ∧ 6000*(bounds n).two ≤ 1279*2^n ∧
  12000*(bounds n).one ≤ 1339*2^n

theorem tight {n : ℕ} (large : 7 ≤ n) : Tight n := by
  induction n, large using Nat.le_induction with
  | base => unfold Tight; decide
  | succ k _ ih =>
    unfold Tight at *
    rw [bounds,pow_succ]
    simp only [nextBounds]
    have a := clip_le (k+1+4) ((bounds k).four+(bounds k).count+2^k/3)
    have b := clip_le (k+1+3) ((bounds k).four+14*2^k/125)
    have c := clip_le (k+1+2) ((bounds k).three+37*2^k/1000)
    have d := clip_le (k+1+1) ((bounds k).two+2^k/100)
    omega

structure Envelope (N n m w : ℝ) : Prop where
  card : 3*m ≤ N
  four : (n+4)*m-2*w ≤ 2*N/3
  three : (n+3)*m-2*w ≤ 146*N/375
  two : (n+2)*m-2*w ≤ 1279*N/6000
  one : (n+1)*m-2*w ≤ 1339*N/12000

variable {n m u : ℕ}

theorem table (d : Discrete n m u) (large : 7 ≤ n) :
    Envelope (2^n) n m u := by
  have ⟨a,b,c,e,f⟩ := tight large
  have ⟨p,q,r,s,t⟩ := d
  have h1 : 3*(n+4)*m ≤ 6*u+2*2^n := by rw [mul_assoc];omega
  have h2 : 375*((n+3)*m) ≤ 750*u+146*2^n := by omega
  have h3 : 6000*((n+2)*m) ≤ 12000*u+1279*2^n := by omega
  have h4 : 12000*((n+1)*m) ≤ 24000*u+1339*2^n := by omega
  constructor
  · exact_mod_cast (show 3*m ≤ 2^n by omega)
  · have : 3*((n:ℝ)+4)*m ≤ 6*u+2*2^n := by exact_mod_cast h1
    linarith only [this]
  · have : 375*(((n:ℝ)+3)*m) ≤ 750*u+146*2^n := by exact_mod_cast h2
    linarith only [this]
  · have : 6000*(((n:ℝ)+2)*m) ≤ 12000*u+1279*2^n := by exact_mod_cast h3
    linarith only [this]
  have : 12000*(((n:ℝ)+1)*m) ≤ 24000*u+1339*2^n := by exact_mod_cast h4
  linarith only [this]

lemma short_table (d : Discrete n m u) (small : n ≤ 6) :
    m ≤ 19 ∧ 8*m ≤ 2*u+12 ∧ 9*m ≤ 2*u+24 := by
  obtain ⟨a,b,c,e,f⟩ := d
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [bounds,nextBounds,clip] at * <;> omega


end Frankl.LevelGap
