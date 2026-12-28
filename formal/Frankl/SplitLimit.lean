module

public import Frankl.BinaryAverage

/-!
# The cost recurrence under dilation by powers of two
-/

@[expose] public section
namespace Frankl.SplitLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def cost (a b r : ℕ) : ℝ :=
  (r+2:ℝ)*b - 2^r*b/(max a (3*b):ℕ) - Frankl.F b

/-- Allow a full unit of slack for integer rounding, at every positive increment. -/
def Test (D : ℕ → ℝ) :=
  ∀ a b : ℕ, 3 ≤ a → 0 < b → ∃ r, D (a+b) ≤ D a + cost a b r + 1

def Midpoints (D : ℕ → ℝ) :=
  ∀ a b : ℕ, 3 ≤ a → 2*D (a+b) ≤ D a + D (a+2*b)

def Lower (D : ℕ → ℝ) (c z : ℝ) :=
  ∀ m : ℕ, 3 ≤ m → (m:ℝ)*lg m/2+c*m-z ≤ D m

theorem double (a b r : ℕ) :
    cost (a*2) (b*2) (r+1) = 2*cost a b r + b := by
  have h : max (a*2) (3*(b*2)) = max a (3*b)*2 := by
    rw [← Nat.mul_assoc]
    rcases le_total a (3*b) with u|u
    · rw [max_eq_right u, max_eq_right (Nat.mul_le_mul_right 2 u)]
    rw [max_eq_left u,max_eq_left (Nat.mul_le_mul_right 2 u)]
  unfold cost
  rw [h,Nat.mul_comm b 2,F_even,pow_succ]
  push_cast
  have t : 2^r*2*(2*(b:ℝ))/((↑(max a (3*b)):ℝ)*2) =
      2*(2^r*b/(↑(max a (3*b)):ℝ)) := by
    rw [show (2:ℝ)^r*2*(2*b)=2*(2^r*b)*2 by ring,
      mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0)]
    ring
  push_cast at t
  rw [t]
  ring

theorem scale (a b r k : ℕ) :
    cost (a*2^k) (b*2^k) (r+k) = 2^k*(cost a b r + k*(b:ℝ)/2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← Nat.mul_assoc,← Nat.mul_assoc b,← Nat.add_assoc,double,ih]
    push_cast
    rw [pow_succ]
    ring



variable {D : ℕ → ℝ} {c z : ℝ}

lemma best_rank {a b r : ℕ} (bp : 0 < b) (lo : max a (3*b) ≤ 2^r)
    (hi : 2^r ≤ 2*max a (3*b)) (i : ℕ) : cost a b i ≤ cost a b r := by
  let q := max a (3*b)
  have p : 0 < (q:ℝ) := by unfold q; positivity
  have grow (j : ℕ) (s : j < r) : cost a b j ≤ cost a b (j+1) := by
    have u := (Nat.pow_le_pow_right (by decide : 0 < 2) s).trans hi
    rw [pow_succ] at u
    have g : (2:ℝ)^j ≤ q := by exact_mod_cast (show 2^j ≤ q by unfold q;omega)
    unfold cost
    change (j+2:ℝ)*b-2^j*b/q-Frankl.F b ≤ (↑(j+1:ℕ)+2:ℝ)*b-2^(j+1)*b/q-Frankl.F b
    rw [Nat.cast_succ,pow_succ]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) b)]
  have drop (j : ℕ) (s : r ≤ j) : cost a b (j+1) ≤ cost a b j := by
    have g : (q:ℝ) ≤ 2^j := by exact_mod_cast lo.trans (Nat.pow_le_pow_right (by decide) s)
    unfold cost
    change (↑(j+1:ℕ)+2:ℝ)*b-2^(j+1)*b/q-Frankl.F b ≤ (j+2:ℝ)*b-2^j*b/q-Frankl.F b
    rw [Nat.cast_succ,pow_succ]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) b)]
  rcases le_total i r with h|h
  · suffices ∀ k ≤ r, i ≤ k → cost a b i ≤ cost a b k from this _ le_rfl h
    intro k u w
    induction k, w using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (grow j u)
  induction i,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (drop j h).trans ih

lemma Test.step (p : Test D) {a b d r : ℕ} (k : ℕ) (h : 3 ≤ a) (g : 0 < b)
    (add : a+b=d) {v : ℝ} (value : cost a b r = v)
    (lo : max a (3*b) ≤ 2^r) (hi : 2^r ≤ 2*max a (3*b)) :
    D (d*2^k) ≤ D (a*2^k) + 2^k*(v + k*(b:ℝ)/2) + 1 := by
  have y : 3 ≤ a*2^k := h.trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨i,u⟩ := p _ _ y (show 0 < b*2^k by positivity)
  have e : max (a*2^k) (3*(b*2^k)) = max a (3*b)*2^k := by
    rw [← Nat.mul_assoc]
    rcases le_total a (3*b) with h|h
    · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_right _ h)]
    rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_right _ h)]
  have z := best_rank (a:=a*2^k) (b:=b*2^k) (r:=r+k) (by positivity)
    (by rw [e,pow_add]; exact Nat.mul_le_mul_right _ lo)
    (by rw [e,pow_add,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hi) i
  rw [scale,value] at z
  rw [← Nat.add_mul,add] at u
  linarith only [u,z]

lemma costs :
    cost 8 2 3 = 7 ∧ cost 9 3 4 = 32/3 ∧ cost 12 4 4 = 44/3 ∧
    cost 16 5 4 = 20 ∧ cost 21 7 5 = 88/3 ∧ cost 28 8 5 = 244/7 ∧
    cost 36 12 6 = 164/3 ∧ cost 48 16 6 = 224/3 := by
  have z : Frankl.F 2=1 ∧ Frankl.F 3=2 ∧ Frankl.F 4=4 ∧ Frankl.F 5=5 ∧
      Frankl.F 7=9 ∧ Frankl.F 8=12 ∧ Frankl.F 12=20 ∧ Frankl.F 16=32 := by
    norm_num [Frankl.F]
  obtain ⟨a,b,c,d,e,f,g,h⟩ := z
  norm_num [cost,a,b,c,d,e,f,g,h]

theorem Test.three_steps (p : Test D) (conv : Midpoints D) (k : ℕ) :
    D (16*2^k) ≤ D (8*2^k) + 2^k*(4*(k:ℝ)+173/6) + 5/2 := by
  obtain ⟨a,b,c,_⟩ := costs
  have x := p.step k (by decide) (by decide) (show 8+2=10 by decide) a (by decide) (by decide)
  have y := p.step k (by decide) (by decide) (show 9+3=12 by decide) b (by decide) (by decide)
  have t := p.step k (by decide) (by decide) (show 12+4=16 by decide) c (by decide) (by decide)
  have g : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have mid := conv (8*2^k) (2^k) (by omega)
  rw [show 8*2^k+2^k=9*2^k by ring,← Nat.add_mul,show 8+2=10 by decide] at mid
  push_cast at x y t
  linarith only [mid,x,y,t]

theorem Test.five_steps (p : Test D) (k : ℕ) :
    D (64*2^k) ≤ D (16*2^k) + 2^k*(24*(k:ℝ)+4484/21) + 5 := by
  obtain ⟨_,_,_,a,b,c,d,e⟩ := costs
  have x := p.step k (by decide) (by decide) (show 16+5=21 by decide) a (by decide) (by decide)
  have y := p.step k (by decide) (by decide) (show 21+7=28 by decide) b (by decide) (by decide)
  have t := p.step k (by decide) (by decide) (show 28+8=36 by decide) c (by decide) (by decide)
  have s := p.step k (by decide) (by decide) (show 36+12=48 by decide) d (by decide) (by decide)
  have u := p.step k (by decide) (by decide) (show 48+16=64 by decide) e (by decide) (by decide)
  push_cast at x y t s u
  linarith only [x,y,t,s,u]


end Frankl.SplitLimit
