module

public import Frankl.DenseFill

/-!
# Optimal constants at an infinite sequence of dyadic density thresholds
-/

@[expose] public section
namespace Frankl.DenseLimit
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean Avoidance

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def density (k : ℕ) := (16-1/2^(2*k):ℝ)/48

noncomputable def shape (R : ℝ) := 2-R/3+lg R/2

variable {k r t : ℕ} {N R a b m d : ℝ}

lemma interval (k : ℕ) : 5/16 ≤ density k ∧ density k < 1/3 := by
  have h : 0 < (1:ℝ)/2^(2*k) := by positivity
  have u : (1:ℝ)/2^(2*k) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact one_le_pow₀ (by norm_num))
  unfold density
  constructor <;> linarith only [h,u]

lemma density_first : density 0 = 5/16 := by norm_num [density]

lemma exact_parameter (tk : t=k+r) (e : 3*m+2^(2*r)=16*2^(2*t)) :
    m = density k*2^(2*t+4) := by
  have u : (2:ℝ)^(2*t)=2^(2*k)*2^(2*r) := by rw [tk,mul_add,pow_add]
  rw [density,pow_add,u]
  rw [u] at e
  field_simp
  linarith only [e]

lemma antitone (l : 3 ≤ a) (u : a ≤ b) : shape b ≤ shape a := by
  have p : 0 < a := by linarith
  have w := log_ratio p u
  have z : (lg b-lg a)*3 ≤ 2*(b-a) := by
    rcases le_total (lg b-lg a) 0 with h|h
    · linarith only [h,u]
    linarith only [w,mul_le_mul_of_nonneg_left l h]
  unfold shape
  linarith only [z]

lemma start_dim (p : Discrete t k r) (u : 2 ≤ k) (h : t ≤ 4) :
    16*k < 5*2^t := by
  have q := p.count
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [LevelGap.bounds,nextBounds,clip] at q <;> omega

lemma normalized (p : 0 < m) {w : ℝ} (f : (t:ℝ)*m-2*w+4*m < 2/3*2^t) :
    shape (2^t/m) < w/m-lg m/2 := by
  rw [shape,log_width _ p]
  field_simp
  linarith only [f]

theorem strict_lower (cl : Joined P) (r : Reduces P) (p : P ⊆ V.powerset) (u : 2 ≤ #P)
    (k : ℕ) (e : density k*2^#V ≤ #P) :
    shape (1/density k) < ClassAverage.gap P := by
  have h := (interval k).1
  have z : 0 < density k := by linarith
  have w : (0:ℝ) < #P := by exact_mod_cast (show 0 < #P by omega)
  have t : 5 ≤ #V := by
    by_contra! v
    have g := discrete cl r V
    rw [inter_eq_left.mpr p] at g
    have q : 16*(#P:ℝ) < 5*2^#V := by exact_mod_cast start_dim g u (by omega)
    linarith only [q,e,mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^#V by positivity)]
  obtain ⟨c,f⟩ := four cl r V t
  rw [inter_eq_left.mpr p] at c f
  exact lt_of_le_of_lt (antitone ((le_div_iff₀ w).mpr c)
    ((div_le_div_iff₀ w z).mpr (by linarith only [e]))) (normalized w f)


variable {S : Finset ℕ} {P : CubeFamily ℕ}

lemma Exact.fraction (h : Exact t r S P) (tk : t=k+r) :
    (#P:ℝ) = density k*2^#S := by
  rw [h.dim]
  exact exact_parameter tk (by exact_mod_cast h.count)

lemma Exact.plenty (h : Exact t r S P) (tk : t=k+r) :
    5*(2^t:ℝ)^2 ≤ #P ∧ t ≤ #P := by
  have z := mul_le_mul_of_nonneg_right (interval k).1
    (show (0:ℝ) ≤ 2^#S by positivity)
  rw [← h.fraction tk,h.dim,pow_add,two_mul t,pow_add] at z
  have c : 5*(2^t:ℝ)^2 ≤ #P := by linarith only [z]
  have f : (t:ℝ) < 2^t := by exact_mod_cast (Nat.lt_two_pow_self (n:=t))
  have u : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  have v : (t:ℝ) ≤ #P := by nlinarith only [c,f,u]
  exact ⟨c,by exact_mod_cast v⟩

lemma loss_to_gap {w : ℝ} (e : 4 ≤ t) (u : 5*(2^t:ℝ)^2 ≤ m)
    (f : 3*(2*w-(2*(t:ℝ)+8)*m)+32*2^(2*t) ≤ (30+28*t)*2^t) :
    w/m-lg m/2 < shape (2^(2*t+4)/m)+2*t/2^t := by
  have p : 0 < m := lt_of_lt_of_le (by positivity) u
  have z : (4:ℝ) ≤ t := by exact_mod_cast e
  have b : (30+28*(t:ℝ))*2^t < 12*(t/2^t*m) := by
    have y : 5*(t:ℝ)*2^t ≤ t/2^t*m := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ t by positivity)]
    have q := mul_le_mul_of_nonneg_right z (show 0 ≤ (2:ℝ)^t by positivity)
    linarith only [y,q,show 0 < (2:ℝ)^t by positivity]
  rw [shape,log_width _ p,sub_lt_iff_lt_add,div_lt_iff₀ p]
  push_cast
  rw [pow_add]
  have q : (2:ℝ)^(2*t)*2^4/m*m = 2^(2*t)*2^4 := div_mul_cancel₀ _ p.ne'
  rw [mul_div_assoc 2 (t:ℝ) (2^t)]
  linarith only [q,f,b]

theorem Exact.rate (h : Exact t r S P) (tk : t=k+r) (e : 4 ≤ t) :
    ClassAverage.gap P < shape (1/density k)+2*t/2^t := by
  have d : (2:ℝ)^#S/#P = 1/density k := by
    have z : 0 < density k := by linarith only [(interval k).1]
    rw [h.fraction tk]
    field_simp
  rw [← d,h.dim]
  exact loss_to_gap e (h.plenty tk).1 h.loss

end Frankl.DenseLimit
