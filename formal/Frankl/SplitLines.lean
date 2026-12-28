module

public import Frankl.LineCosts

/-!
# All column splits against a dyadic pair of lines
-/

@[expose] public section
namespace Frankl.BinaryGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


structure Budget (b q : ℕ) (v : ℝ) : Prop where
  positive : 0 < b
  size : 3*b ≤ q
  third : (b:ℝ)*lg b/2+8*b/3 ≤ v
  rank : ∀ k : ℕ, (k+2:ℝ)*b ≤ v + 2^k*b/q + Frankl.F b

variable {a w v : ℝ} {b k q t : ℕ}

theorem budget (p : P ⊆ V.powerset) (cl : Joined P) (pos : 0 < #P)
    (size : 3*#P ≤ q) (limit : q*#(cone V P) ≤ #P*2^#V) :
    Budget #P q (mass P+#P) := by
  have sq : 0 < q := by omega
  have h := Nat.mul_le_mul_right #(cone V P) size
  rw [mul_comm 3 #P,mul_assoc] at h
  have small := Nat.le_of_mul_le_mul_left (h.trans limit) pos
  refine ⟨pos,size,by linarith only [one_third p cl pos small],?_⟩
  intro r
  have z := real_rank p cl limit sq pos r
  have u : 0 < (#P:ℝ) := by exact_mod_cast pos
  rw [le_div_iff₀ u,line,sub_mul,div_mul_eq_mul_div] at z
  linarith only [z]

lemma Budget.pos (h : Budget b q v) : 0 < (q:ℝ) := by
  have := h.positive
  have := h.size
  exact_mod_cast (by omega : 0 < q)

lemma Budget.order (h : Budget b q v) : 3*(b:ℝ) ≤ q := by
  exact_mod_cast h.size

def Paid (t : ℕ) (x y : ℝ) :=
  left t x + 5/4 ≤ y ∧ right t x + 5/4 ≤ y

lemma same_line (f : Lines a w) (pay : ((t:ℝ)/2+13/6)*b ≤ v) :
    Paid t (a+b) (w+v) := by
  obtain ⟨l,r⟩ := f t
  unfold Paid left right at *
  constructor <;> linarith only [l,r,pay,Nat.cast_nonneg (α:=ℝ) b]

lemma Budget.large (h : Budget b q v) (f : Lines a w) (g : 2^t ≤ 2*b) :
    Paid t (a+b) (w+v) := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast h.positive
  have y := log_le_log (by positivity) (show (2:ℝ)^t ≤ 2*b by exact_mod_cast g)
  have z : lg (2^t) ≤ lg (2*b) := div_le_div_of_nonneg_right y ln.le
  rw [log_dyadic,log_prod (by norm_num) bp,show lg 2=1 by simp [lg,ln.ne']] at z
  exact same_line f (by linarith only [h.third,mul_le_mul_of_nonneg_right z bp.le])



lemma Budget.lower_line (h : Budget b q v) (f : Lines a w) (l : a ≤ q)
    (tpos : 0 < t) (u : 2*(Frankl.F b:ℝ) ≤ (t-2:ℝ)*b) :
    left t (a+b) + 5/4 ≤ w+v := by
  have i := h.rank t
  rcases le_total (q:ℝ) (2^t) with s|s
  · have y := first_slope h.pos s l h.order
    have j := shift_line tpos f
    unfold left at *
    linarith only [u,i,y,j]
  have y : (2:ℝ)^t*b/q ≤ b := by
    apply (div_le_iff₀ h.pos).mpr
    linarith only [mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) b)]
  have j := (f t).1
  unfold left at *
  linarith only [u,i,y,j]

lemma Budget.small (h : Budget b q v) (f : Lines a w) (l : a ≤ q) (g : 4*b ≤ 2^t) :
    Paid t (a+b) (w+v) := by
  have p := h.positive
  have u : 2*(Frankl.F b:ℝ) ≤ (t-2:ℝ)*b := by
    have c := (simultaneous t b).1 (by omega)
    have y : 2*(b:ℝ)+2*Frankl.F b ≤ t*b := by exact_mod_cast c
    linarith only [y]
  have pos : 0 < t := by by_contra! z; rw [show t=0 by omega,pow_zero] at g; omega
  rcases le_total (8*(a+b)) (11*2^t) with d|d
  · have e := h.lower_line f l pos u
    exact ⟨e,(add_le_add_left (join_order d) _).trans e⟩
  have e := higher h.pos (Nat.cast_nonneg (α:=ℝ) b)
    (show (b:ℝ) ≤ 2^t/4 by
      linarith only [show 4*(b:ℝ) ≤ 2^t by exact_mod_cast g]) d l
  have y := h.rank (t+1)
  rw [Nat.cast_succ,pow_succ,mul_comm ((2:ℝ)^t) 2] at y
  exact same_line f (by linarith only [u,e,y,Nat.cast_nonneg (α:=ℝ) b])



lemma Budget.center (h : Budget b q v) (f : Lines a w) (l : a ≤ q)
    (lo : 2^k ≤ b) (hi : b ≤ 2*2^k) :
    Paid (k+2) (a+b) (w+v) := by
  have d : (2:ℝ)^(k+2)=4*2^k := by ring
  have m : (2:ℝ)^k ≤ b := by exact_mod_cast lo
  have o : 0 ≤ (2:ℝ)^k := by positivity
  rcases le_total (q:ℝ) (4*2^k) with g|g
  · have e := low_profile lo (show 3*b ≤ 4*2^k from
      by exact_mod_cast h.order.trans g)
    have u : 2*(Frankl.F b:ℝ) ≤ ((↑(k+2:ℕ):ℝ)-2)*b := by
      push_cast
      rw [add_sub_cancel_right]
      exact_mod_cast e
    have y := h.lower_line f l (by omega) u
    have v : 8*(a+b) ≤ 11*2^(k+2) := by
      rw [d]
      linarith only [h.order,l,g,o]
    exact ⟨y,(add_le_add_left (join_order v) _).trans y⟩
  obtain ⟨u,r⟩ := two_bounds lo hi
  have x := first_residue h.pos o (Nat.cast_nonneg (α:=ℝ) b) h.order g u
  have y := second_residue h.pos l m o h.order g r
  have z := h.rank (k+2+1)
  rw [pow_succ,d,show 4*(2:ℝ)^k*2=8*2^k by ring] at z
  have l₀ := (f (k+2)).1
  have r₀ := high_line (t:=k+2) f
  rw [d,show 11*(4*(2:ℝ)^k)/8=11*2^k/2 by ring] at r₀
  unfold residue at x y
  unfold slack at y
  unfold Paid left right at *
  push_cast at z l₀ r₀ ⊢
  constructor
  · linarith only [x,z,l₀]
  linarith only [y,z,r₀]

theorem Budget.split (h : Budget b q v) (f : Lines a w) (l : a ≤ q) :
    Lines (a+b) (w+v) := by
  intro t
  by_cases z : 2^t ≤ 2*b
  · exact h.large f z
  by_cases s : 4*b ≤ 2^t
  · exact h.small f l s
  have p := h.positive
  rcases t with _|_|k
  · norm_num at z; omega
  · norm_num at z; omega
  rw [pow_succ,pow_succ] at z s
  exact h.center f l (by omega) (by omega)


end Frankl.BinaryGap
