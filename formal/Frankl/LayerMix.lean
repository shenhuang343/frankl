module

public import Frankl.PriceInterpolation

/-!
# Nine endpoint comparisons cover all positive class sizes
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b t e u v β γ z p L T R : ℝ} {f g : ℝ → ℝ → ℝ}

structure Sound (C : CubeFamily α) (L T : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  total : L*#C-T ≤ ∑ X ∈ C, f #(gens C X) (omissions #(gens C X))
  mono (x u v : ℝ) : u ≤ v → f x u ≤ f x v
  piece (k : ℕ) (_h : 2 ≤ k) (a : ℝ) : 0 ≤ a → a ≤ 1 →
    f ((1+a)*2^k) (k+a) ≤ (1-a)*f (2^k) k + a*f (2^(k+1)) (k+1)
  last (x : ℝ) : 128 ≤ x → f x (6+x/128) ≤ f 128 7+(x-128)/128

theorem component (h : Charges C T z γ β u v) (r : Order u v t e a b)
    (w : β = 2 ∨ e=t ∧ a=b) (s : Pieces t e a b)
    (d : 0 ≤ z) (x : 0 ≤ γ) (y : γ ≤ 1) (L : ℝ) :
    Sound C L T (fee L z γ β t e a b) := by
  refine ⟨h L t e a b r w,?_,fun _ k _ l m => between s k l m x,
    fun _ l => after s l x d r.fst⟩
  intro j i k m
  rw [as_bill,as_bill]
  linarith only [Truncation.bill_mono (L:=L) (x:=j) (t:=t) y m]

theorem merge (s : Sound C L T f) (t : Sound C L T g) (h : 0 ≤ p) (k : p ≤ 1) :
    Sound C L T (mix p f g) := by
  have d := sub_nonneg.mpr k
  constructor
  · unfold mix
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left s.total h,mul_le_mul_of_nonneg_left t.total d]
  · intro x u v e
    exact add_le_add (mul_le_mul_of_nonneg_left (s.mono _ _ _ e) h)
      (mul_le_mul_of_nonneg_left (t.mono _ _ _ e) d)
  · intro j h₂ a u v
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (s.piece j h₂ a u v) h,
      mul_le_mul_of_nonneg_left (t.piece j h₂ a u v) d]
  intro x e
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (s.last x e) h,
    mul_le_mul_of_nonneg_left (t.last x e) d]

structure Pass (f : ℝ → ℝ → ℝ) (R : ℝ) : Prop where
  slope : 1/128 ≤ R
  three : f 3 (4/3) ≤ R*3
  powers (k : ℕ) : k ≤ 7 → f (2^k) k ≤ R*2^k

theorem Sound.point (s : Sound C L T f) (r : Pass f R) (j : ℕ) (p : 0 < j) :
    f j (omissions j) ≤ R*j := by
  have n : j ≤ 2^j := Nat.lt_two_pow_self.le
  by_cases b : 128 ≤ j
  · have a : (128:ℝ) ≤ j := by exact_mod_cast b
    have u := r.powers 7 le_rfl
    norm_num at u
    have h := MinimumShadow.line _ _ 7 n p
    norm_num at h
    apply (s.mono _ _ _ h).trans
    exact (s.last j a).trans (by
      linarith only [u,mul_le_mul_of_nonneg_right r.slope (sub_nonneg.mpr a)])
  rcases lt_or_ge j 4 with a|a
  · have i := r.powers 0 (by decide)
    have u := r.powers 1 (by decide)
    have w := r.three
    have two : Frankl.F 2 = 1 := by simpa using Frankl.F_even 1
    have three : Frankl.F 3 = 2 := by
      have z := Frankl.F_odd 1
      norm_num [two] at z
      exact z
    rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with t|t|t <;> rw [t] <;>
      norm_num [omissions,two,three] at i u w ⊢
    · exact i
    · exact u
    exact w
  let k := Nat.log 2 j
  have d₂ : 2 ≤ k := Nat.le_log_of_pow_le (by decide) a
  have l : 2^k ≤ j := Nat.pow_log_le_self _ p.ne'
  have m : k < 7 := by
    by_contra! q
    have w := Nat.pow_le_pow_right (by decide : 0 < 2) q
    norm_num at w
    omega
  have x : (2:ℝ)^k ≤ j := by exact_mod_cast l
  have y : (j:ℝ) < 2^(k+1) := by exact_mod_cast
    (show j < 2^(k+1) from Nat.lt_pow_succ_log_self (by decide) _)
  rw [pow_succ] at y
  let a : ℝ := j/2^k-1
  have g : 0 ≤ a := sub_nonneg.mpr ((one_le_div (by positivity)).mpr x)
  have h : a ≤ 1 := by
    unfold a
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [y]
  have e : (1+a)*2^k = j := by
    unfold a
    rw [add_sub_cancel,div_mul_cancel₀ _ (by positivity)]
  have d : omissions j ≤ k+a := by
    unfold a
    linarith only [MinimumShadow.line _ _ k n p]
  apply (s.mono _ _ _ d).trans
  have q := s.piece k d₂ a g h
  rw [e,pow_succ] at q
  apply q.trans
  have u := mul_le_mul_of_nonneg_left (r.powers k m.le) (sub_nonneg.mpr h)
  have v := mul_le_mul_of_nonneg_left (r.powers (k+1) m) g
  rw [Nat.cast_add,Nat.cast_one,pow_succ] at v
  linarith only [u,v,congrArg (R*·) e]

theorem Sound.bound (s : Sound C L T f) (r : Pass f R) :
    L*#C-T ≤ R*#(domain C) := by
  apply s.total.trans
  rw [← volume,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun _ _ => s.point r _ (gen_pos _ _)

end Frankl.LevelGap
