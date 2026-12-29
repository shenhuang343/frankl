module

public import Frankl.UniformLoss

/-!
# An integral alternative for simultaneous nonnegative prices
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {T : Type} {E : Type*} [Fintype T]
  {L : E → T → ℝ} {u b : ℝ}

noncomputable def overrun (x : T → ℝ) := ∑ i, (max (x i) 0)^2

lemma cap_square (x y : ℝ) :
    (max (x+y) 0)^2 ≤ (max x 0)^2 + 2*max x 0*y+y^2 := by
  rcases le_total 0 x with a|a
  · rw [max_eq_left a]
    rcases le_total 0 (x+y) with b|b
    · rw [max_eq_left b];exact le_of_eq (by ring)
    rw [max_eq_right b]
    nlinarith only [sq_nonneg (x+y)]
  rw [max_eq_right a]
  rcases le_total 0 (x+y) with b|b
  · rw [max_eq_left b]
    simpa using pow_le_pow_left₀ b (add_le_of_nonpos_left a) 2
  rw [max_eq_right b]
  simpa using sq_nonneg y

lemma overrun_step {x y : T → ℝ} (m : (∑ i, max (x i) 0*y i) ≤ 0)
    (v : ∑ i, (y i)^2 ≤ b) :
    overrun (fun i => x i+y i) ≤ overrun x+b := by
  have a := sum_le_sum (s:=univ) (fun i _ => cap_square (x i) (y i))
  simp only [sum_add_distrib,mul_assoc,←mul_sum] at a
  unfold overrun
  linarith only [a,m,v]

def control (L : E → T → ℝ) (u b : ℝ) :=
  ∀ z : T → ℝ, (∀ i, 0 ≤ z i) →
    ∃ j : E, (∑ i, z i*(L j i+u)) ≤ 0 ∧ (∑ i, (L j i+u)^2) ≤ b

noncomputable def loadAt {n : ℕ} (L : E → T → ℝ) (u : ℝ) (f : Fin n → E) (i : T) :=
  ∑ j, (L (f j) i+u)

lemma play (c : control L u b) (n : ℕ) :
    ∃ f : Fin n → E, overrun (loadAt L u f) ≤ n*b := by
  induction n with
  | zero => exact ⟨Fin.elim0,by simp [overrun,loadAt]⟩
  | succ n ih =>
    obtain ⟨f,h⟩ := ih
    let x := loadAt L u f
    obtain ⟨j,d,w⟩ := c (fun i => max (x i) 0) fun _ => le_max_right ..
    let g : Fin (n+1) → E := Fin.cons j f
    have e : loadAt L u g = fun i => x i+(L j i+u) := by
      funext i
      simp only [x,loadAt,Fin.sum_univ_succ,g,Fin.cons_zero,Fin.cons_succ,add_comm]
    refine ⟨g,?_⟩
    rw [e,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (overrun_step (x:=x) (y:=fun i => L j i+u) d w).trans (add_le_add_left h _)


lemma overrun_negative {n : ℕ} {f : Fin n → E} (z : 0 < u) (a : 0 ≤ b)
    (e : b/u^2 < n) (h : overrun (loadAt L u f) ≤ n*b) :
    ∀ i, ∑ j, L (f j) i < 0 := by
  intro i
  have d : (0:ℝ) < n := lt_of_le_of_lt (div_nonneg a (sq_nonneg _)) e
  have l := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp e) d
  by_contra! g
  have s : (n:ℝ)*u ≤ max (loadAt L u f i) 0 := by
    refine le_trans ?_ (le_max_left ..)
    rw [loadAt,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_add_of_nonneg_left g
  have t := pow_le_pow_left₀ (mul_nonneg d.le z.le) s 2
  have w := t.trans ((single_le_sum (s:=univ)
    (f:=fun x => (max (loadAt L u f x) 0)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans h)
  nlinarith only [w,l]

variable [DecidableEq T] [Nonempty T]

theorem negative_combination
    (h : ¬ ∃ p ∈ simplex univ, ∀ j : E, 0 ≤ ∑ i, p i * L j i) :
    ∃ n : ℕ, ∃ f : Fin n → E, ∀ i, ∑ j, L (f j) i < 0 := by
  push Not at h
  obtain ⟨u,b,z,a,c⟩ := bounded_loss h
  obtain ⟨n,e⟩ := exists_nat_gt (b/u^2)
  obtain ⟨f,g⟩ := play c n
  exact ⟨n,f,overrun_negative z a e g⟩

theorem nonnegative_prices_iff :
    (∃ p ∈ simplex univ, ∀ j : E, 0 ≤ ∑ i, p i * L j i) ↔
    ∀ n : ℕ, ∀ f : Fin n → E, ∃ i, 0 ≤ ∑ j, L (f j) i := by
  constructor
  · rintro ⟨p,h,d⟩ n f
    by_contra! c
    have k : 0 ≤ ∑ j, ∑ i, p i * L (f j) i := sum_nonneg fun j _ => d _
    rw [sum_comm] at k
    simp only [←mul_sum] at k
    have e : ∃ i, 0 < p i := by
      by_contra! m
      have g := sum_nonpos (s:=univ) (fun i _ => m i)
      rw [show ∑ i, p i=1 from h.2] at g
      exact zero_lt_one.not_ge g
    obtain ⟨i,u⟩ := e
    exact k.not_gt (sum_neg' (fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (h.1.1 i) (c i).le)
      ⟨i,mem_univ _,mul_neg_of_pos_of_neg u (c i)⟩)
  intro b
  by_contra! q
  obtain ⟨n,f,g⟩ := negative_combination (L:=L) (by push Not;exact q)
  obtain ⟨i,v⟩ := b n f
  exact (g i).not_ge v

end Frankl.FiniteThreshold
