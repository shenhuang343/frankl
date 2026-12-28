module

public import Frankl.LargeGap

/-!
# Two affine lower bounds in each dyadic interval
-/

@[expose] public section
namespace Frankl.BinaryGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def left (t : ℕ) (x : ℝ) := (t/2+2)*x - 43*2^t/48

noncomputable def right (t : ℕ) (x : ℝ) := (t/2+13/6)*x - 9*2^t/8

def Lines (x w : ℝ) :=
  ∀ t : ℕ, left t x + 5/4 ≤ w ∧ right t x + 5/4 ≤ w

variable {t : ℕ} {x w : ℝ}

lemma join_order (p : 8*x ≤ 11*2^t) : right t x ≤ left t x := by
  unfold left right
  linarith only [p]

lemma kink : lg (11/8) ≤ 43/88 := by
  have k := log_le_log (by positivity) (by norm_num : (11:ℝ)^15 ≤ 2^52)
  rw [log_pow,log_pow] at k
  push_cast at k
  unfold lg
  apply (div_le_iff₀ ln).mpr
  rw [log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow]
  push_cast
  linarith only [k,ln]

lemma at_bend (t : ℕ) : lg (2^t*(11/8)) ≤ t+43/88 := by
  rw [log_prod (by positivity) (by norm_num),log_dyadic]
  linarith only [kink]

lemma left_bound (lo : 2^t ≤ x) (hi : 8*x ≤ 11*2^t) :
    x*lg x/2+53*x/48 ≤ left t x := by
  have p : 0 < (2:ℝ)^t := by positivity
  have z := chord_bound (x:=2^t) (y:=2^t*(11/8)) p.le (by positivity)
    (s:=11*2^t-8*x) (t:=8*(x-2^t)) (by linarith) (by linarith) (by linarith)
    (m:=x) (by ring)
  rw [log_dyadic] at z
  have a := mul_le_mul_of_nonneg_left (at_bend t)
    (show 0 ≤ 8*(x-2^t)*(2^t*(11/8)) from
      mul_nonneg (by linarith) (by positivity))
  unfold left
  apply le_of_mul_le_mul_left _ p
  linarith only [z,a]

lemma right_bound (lo : 11*2^t ≤ 8*x) (hi : x ≤ 2*2^t) :
    x*lg x/2+53*x/48 ≤ right t x := by
  have p : 0 < (2:ℝ)^t := by positivity
  have z := chord_bound (x:=2^t*(11/8)) (y:=2^(t+1)) (by positivity) (by positivity)
    (s:=8*(2*2^t-x)) (t:=8*x-11*2^t) (by linarith) (by linarith) (by linarith)
    (m:=x) (by rw [pow_succ]; ring)
  rw [log_dyadic,pow_succ] at z
  push_cast at z
  have a := mul_le_mul_of_nonneg_left (at_bend t)
    (show 0 ≤ 8*(2*2^t-x)*(2^t*(11/8)) from
      mul_nonneg (by linarith) (by positivity))
  unfold right
  apply le_of_mul_le_mul_left _ p
  linarith only [z,a]



theorem Lines.lower {m : ℕ} (s : Lines m w) (p : 0 < m) :
    (m:ℝ)*lg m/2+53*m/48+5/4 ≤ w := by
  let k := Nat.log 2 m
  have lo : 2^k ≤ m := Nat.pow_log_le_self _ p.ne'
  have hi : m ≤ 2*2^k := by
    have h : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) m
    rw [pow_succ] at h
    omega
  rcases le_total (8*(m:ℝ)) (11*2^k) with u|u
  · exact (add_le_add_left (left_bound (by exact_mod_cast lo) u) _).trans (s k).1
  exact (add_le_add_left (right_bound u (by exact_mod_cast hi)) _).trans (s k).2

lemma tangent (p : 0 < x) (k : ℕ) :
    k*x*log 2 + x-2^k ≤ x*lg x*log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < 2^k/x by positivity)
  rw [log_div (by positivity) p.ne',log_pow] at h
  have a := mul_le_mul_of_nonneg_left h p.le
  rw [mul_sub x (_ / _),mul_div_cancel₀ _ p.ne'] at a
  rw [lg,mul_assoc x,div_mul_cancel₀ _ ln.ne']
  linarith only [a]

lemma lines_top (p : 0 < x) (k : ℕ) :
    left k x ≤ x*lg x/2+5*x/4 ∧ right k x ≤ x*lg x/2+5*x/4 := by
  have u := tangent p k
  have v := tangent p (k+1)
  rw [pow_succ,Nat.cast_succ] at v
  have a : 2/3 ≤ log 2 := by linarith [log_two_gt_d9]
  have b : log 2 ≤ 7/10 := by linarith [log_two_lt_d9]
  have g : 0 < (2:ℝ)^k := by positivity
  unfold left right
  have l := mul_le_mul_of_nonneg_right a p.le
  have h := mul_le_mul_of_nonneg_right b p.le
  have n := mul_le_mul_of_nonneg_right a g.le
  have f := mul_le_mul_of_nonneg_right b g.le
  constructor <;> apply le_of_mul_le_mul_right _ ln <;> linarith only [u,v,l,h,n,f,p,g]



lemma below_lines (p : 0 < x) (g : x*lg x/2+5*x/4+5/4 ≤ w) : Lines x w := by
  intro k
  obtain ⟨a,b⟩ := lines_top p k
  constructor <;> linarith

lemma three_lines (k : ℕ) : left k 3 + 5/4 ≤ 7 ∧ right k 3 + 5/4 ≤ 7 := by
  induction k with
  | zero => norm_num [left,right]
  | succ k ih =>
    by_cases p : k = 0
    · norm_num [p,left,right]
    have l : 2 ≤ (2:ℝ)^k :=
      by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega))
    unfold left right at *
    rw [pow_succ,Nat.cast_succ]
    constructor <;> linarith [ih.1,ih.2]

lemma four_lines (k : ℕ) : left k 4 + 5/4 ≤ 10 ∧ right k 4 + 5/4 ≤ 10 := by
  induction k with
  | zero => norm_num [left,right]
  | succ k ih =>
    by_cases p : k ≤ 1
    · rcases (show k = 0 ∨ k = 1 by omega) with e|e <;> norm_num [e,left,right]
    have l : 4 ≤ (2:ℝ)^k :=
      by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega))
    unfold left right at *
    rw [pow_succ,Nat.cast_succ]
    constructor <;> linarith [ih.1,ih.2]

lemma base_lines (cl : Joined A) (r : Reduces P) (s : A ⊆ P)
    (lo : 3 ≤ #A) (hi : #A ≤ 4) : Lines #A (mass A) := by
  have g := big_mass cl r s lo
  rcases (show #A=3 ∨ #A=4 by omega) with t|t
  · rw [t] at g ⊢
    push_cast at g ⊢
    intro k
    constructor <;> linarith [three_lines k]
  rw [t] at g ⊢
  push_cast at g ⊢
  intro k
  constructor <;> linarith [four_lines k]

lemma small_lines {a b v : ℝ} (u : a ≤ 2) (s : 5 ≤ a+b)
    (ha : a*lg a/2 + 2*(a-1) ≤ w) (hb : b*lg b/2+5*b/3 ≤ v) :
    Lines (a+b) (w+v+b) := by
  have p : 0 < a+b := by linarith
  have e := mul_le_mul_of_nonneg_left (unit (b/(a+b))) p.le
  rw [scaled_h p] at e
  exact below_lines p (by linarith only [u,s,ha,hb,e])


end Frankl.BinaryGap
