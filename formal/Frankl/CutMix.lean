module

public import Frankl.CutChord

/-!
# Convex combinations and a finite test for all class sizes
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {t γ z p L T R : ℝ} {f g : ℝ → ℝ → ℝ}

structure Valid (C : CubeFamily α) (L T : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  total : L*#C-T ≤ ∑ X ∈ C, f #(gens C X) (omissions #(gens C X))
  mono (x u v : ℝ) : u ≤ v → f x u ≤ f x v
  piece (k : ℕ) (a : ℝ) : 0 ≤ a → a ≤ 1 →
    f ((1+a)*2^k) (k+a) ≤ (1-a)*f (2^k) k + a*f (2^(k+1)) (k+1)
  last (x : ℝ) : 128 ≤ x → f x (6+x/128) ≤ f 128 7+(x-128)/128

theorem valid_bill (q : Priced C T γ) (r : Rates z γ) (L : ℝ) (d : Regular t) :
    Valid C L T (bill L γ t) := by
  refine ⟨?_,fun _ _ _ h => bill_mono r.le h,fun k _ s u => chord d r.pos s u k,
    fun _ h => tail d r.pos h⟩
  have u := q t d.1
  have e : ∑ X ∈ C, bill L γ t #(gens C X) (omissions #(gens C X)) =
      L*#C - ∑ X ∈ C, unitCost t γ #(gens C X) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    apply sum_congr rfl
    intro X _
    unfold bill unitCost unpaid
    ring
  rw [e]
  exact sub_le_sub_left u _

noncomputable def mix (p : ℝ) (f g : ℝ → ℝ → ℝ) (x y : ℝ) :=
  p*f x y+(1-p)*g x y

theorem blend (s : Valid C L T f) (t : Valid C L T g) (h : 0 ≤ p) (k : p ≤ 1) :
    Valid C L T (mix p f g) := by
  have d := sub_nonneg.mpr k
  constructor
  · unfold mix
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left s.total h,mul_le_mul_of_nonneg_left t.total d]
  · intro x u v e
    exact add_le_add (mul_le_mul_of_nonneg_left (s.mono _ _ _ e) h)
      (mul_le_mul_of_nonneg_left (t.mono _ _ _ e) d)
  · intro j a u v
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left (s.piece j a u v) h,
      mul_le_mul_of_nonneg_left (t.piece j a u v) d]
  intro x e
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (s.last x e) h,
    mul_le_mul_of_nonneg_left (t.last x e) d]

def Checks (f : ℝ → ℝ → ℝ) (R : ℝ) :=
  1/128 ≤ R ∧ ∀ k : ℕ, k ≤ 7 → f (2^k) k ≤ R*2^k

theorem Valid.point (s : Valid C L T f) (r : Checks f R) (j : ℕ) (p : 0 < j) :
    f j (omissions j) ≤ R*j := by
  have n : j ≤ 2^j := Nat.lt_two_pow_self.le
  by_cases b : 128 ≤ j
  · have a : (128:ℝ) ≤ j := by exact_mod_cast b
    have u := r.2 7 le_rfl
    norm_num at u
    have h := MinimumShadow.line _ _ 7 n p
    norm_num at h
    apply (s.mono _ _ _ h).trans
    exact (s.last j a).trans (by
      linarith only [u,mul_le_mul_of_nonneg_right r.1 (sub_nonneg.mpr a)])
  let k := Nat.log 2 j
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
  have q := s.piece k a g h
  rw [e,pow_succ] at q
  apply q.trans
  have u := mul_le_mul_of_nonneg_left (r.2 k m.le) (sub_nonneg.mpr h)
  have v := mul_le_mul_of_nonneg_left (r.2 (k+1) m) g
  rw [Nat.cast_add,Nat.cast_one,pow_succ] at v
  linarith only [u,v,congrArg (R*·) e]

theorem Valid.bound (s : Valid C L T f) (r : Checks f R) :
    L*#C-T ≤ R*#(domain C) := by
  apply s.total.trans
  rw [← volume,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun _ _ => s.point r _ (gen_pos _ _)

end Frankl.Truncation
