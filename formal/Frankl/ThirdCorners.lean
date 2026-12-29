module

public import Frankl.DyadicDensity

/-!
# A two-slope bound at every pair of successive binary thirds
-/

@[expose] public section
namespace Frankl.SharpGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean DenseLimit StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def step (i : ℕ) : ℝ := (1-1/2^(2*i))/3

variable {i r k : ℕ}

lemma start : step 0 = 0 := by norm_num [step]

lemma advance (i : ℕ) : step (i+1) = (1+step i)/4 := by
  unfold step
  rw [mul_add,pow_add]
  field_simp
  ring

lemma reaches (i : ℕ) : step (i+2) = density i := by
  rw [advance,advance,density,step]
  ring

lemma sides (i : ℕ) : 0 ≤ step i ∧ step i < 1/3 := by
  induction i with
  | zero => norm_num [start]
  | succ i ih => rw [advance]; constructor <;> linarith only [ih.1,ih.2]

lemma rising (i : ℕ) : step i < step (i+1) := by
  rw [advance]
  linarith only [(sides i).2]

lemma shift (h : k ≤ 2^r) :
    phi (r+2) (2^r+k) = 2*(2:ℤ)^r + phi r k := by
  have p := full_cube r
  rw [climb]
  unfold phi
  rw [F_pow_add r k h]
  rw [Nat.succ_mul r _,Nat.mul_add]
  have e : (2:ℤ)^r = (↑(2^r:ℕ) : ℤ) := by norm_cast
  rw [e]
  omega

def EitherLine (i : ℕ) (N y t : ℝ) : Prop :=
  4*y-2*step i*N ≤ t ∨ y+step (i+1)*N ≤ t

lemma transfer (i : ℕ) {N y t : ℝ} (u : EitherLine i N y t) :
    EitherLine (i+1) (N*4) (N+y) (2*N+t) := by
  unfold EitherLine at *
  rw [advance (i+1),advance i]
  exact Or.imp (fun a => by linarith only [a]) (fun a => by
    rw [advance] at a
    linarith only [a]) u



theorem successive (i : ℕ) (d : 3*k ≤ 2^r) :
    EitherLine i (2^r) k (phi r k) := by
  induction i generalizing r k with
  | zero =>
    unfold EitherLine
    rw [advance,start]
    by_cases h : 4*k ≤ 2^r
    · rcases corner h with p|p
      · left
        have z : 4*(k:ℝ) ≤ phi r k := by exact_mod_cast p
        linarith only [z]
      right
      have z : (2:ℝ)^r+4*k ≤ 4*phi r k := by exact_mod_cast p
      linarith only [z]
    have x : 2*(k:ℝ) ≤ phi r k := by exact_mod_cast EdgeStability.third d
    have y : (2:ℝ)^r ≤ 4*k := by exact_mod_cast le_of_not_ge h
    right
    linarith only [x,y]
  | succ i ih =>
    by_cases h : 4*k ≤ 2^r
    · left
      rw [advance]
      have x : 2*(k:ℝ) ≤ phi r k := by exact_mod_cast EdgeStability.third d
      have y : 4*(k:ℝ) ≤ 2^r := by exact_mod_cast h
      linarith only [x,y,mul_nonneg (sides i).1 (show 0 ≤ (2:ℝ)^r by positivity)]
    rcases r with _|_|r
    · simp at h d
      omega
    · norm_num at h d
      omega
    rw [pow_add] at h d
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 2^r ≤ k by omega)
    rw [shift (show z ≤ 2^r by omega),pow_add _ r 2]
    push_cast
    norm_num only [show (2:ℝ)^2=4 by norm_num]
    exact transfer i (ih (show 3*z ≤ 2^r by omega))

lemma corner_bound (i : ℕ) (d : 3*k ≤ 2^r) :
    4*(k:ℝ)-2*step i*2^r + 2*Frankl.F k ≤ r*k ∨
    (k:ℝ)+step (i+1)*2^r + 2*Frankl.F k ≤ r*k := by
  have t := successive i d
  unfold EitherLine phi at t
  push_cast at t
  exact Or.imp (fun h => by linarith only [h]) (fun h => by linarith only [h]) t


end Frankl.SharpGap
