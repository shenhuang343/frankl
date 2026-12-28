module

public import Frankl.ShadowProduct

/-!
# Infimum of the mean gap under monotonicity and the internal shadow test
-/

@[expose] public section
namespace Frankl.Avoidance
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability SixTail StoppedFibre

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r t b : ℕ} {D L : CubeFamily ℕ}

lemma square_le (h : 4 ≤ t) : t^2 ≤ 2^t := by
  induction t, h using Nat.le_induction with
  | base => norm_num
  | succ t h ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith

lemma spare (h : 4 ≤ t) : (t:ℝ)^2 ≤ 2^t := by
  exact_mod_cast square_le h

lemma correction (h : 4 ≤ t) : (t:ℝ)/(2*(2^t-1))+1/2^t ≤ 2/t := by
  have e := spare h
  have a : (4:ℝ) ≤ t := by exact_mod_cast h
  have c : 0 < (t:ℝ) := by linarith
  have p : 0 < (2:ℝ)^t-1 := by nlinarith
  rw [show (2:ℝ)/t = 1/t + 1/t by ring]
  apply add_le_add
  · field_simp
    nlinarith
  exact one_div_le_one_div_of_le c (by nlinarith)

theorem product_size (d : ProductData r t b D L) (a : 0 < b) :
    t ≤ #L := by
  obtain ⟨_,_,_,_,x,y,_⟩ := d
  have u : #L = (2^t-1)*b := by
    rw [Nat.sub_mul,one_mul,← x,← y,Nat.add_sub_cancel]
  rw [u]
  have v : t < 2^t := Nat.lt_two_pow_self
  exact le_trans (by omega : t ≤ 2^t-1) (Nat.le_mul_of_pos_right _ a)

theorem product_gap {P : CubeFamily ℕ} (h : Model (range r) P) (g : 0 < #P) (d : ProductData r t #P D L)
    (u : 4 ≤ t) : gap L ≤ gap P+2/t := by
  have p : 0 < (#P:ℝ) := by exact_mod_cast g
  have m := product_size d g
  have y : 0 < (#L:ℝ) := by exact_mod_cast (show 0 < #L by omega)
  have k := spare u
  have a : (4:ℝ) ≤ t := by exact_mod_cast u
  have z : (3:ℝ) ≤ 2^t-1 := by nlinarith
  have b : 0 < (2:ℝ)^t-1 := by linarith
  obtain ⟨_,_,_,_,c,e,_,_,w⟩ := d
  have f : (#L:ℝ)=(2^t-1)*#P := by
    have i : (#L:ℝ)+#P=2^t*#P := by exact_mod_cast (e.trans c)
    linarith only [i]
  have q : mass L / #L = (r+t+2:ℝ)/2+t/(2*(2^t-1)) := by
    rw [div_eq_iff y.ne',add_mul,div_mul_eq_mul_div,
      show (t:ℝ)/(2*(2^t-1))*#L = t*(#P:ℝ)/2 by rw [f]; field_simp]
    linarith only [w]
  have w' := h.2.2
  rw [card_range] at w'
  have j : mass P / #P = (r+2:ℝ)/2 := (div_eq_iff p.ne').mpr (by linarith only [w'])
  have l := log_tick z
  rw [sub_add_cancel,log_dyadic] at l
  unfold ClassAverage.gap
  rw [j,q,f,log_prod b p]
  linarith only [l,correction u]



def attainable (m : ℕ) : Set ℝ :=
  {x | ∃ (V : Finset ℕ) (P : CubeFamily ℕ), V.Nonempty ∧ High V P ∧ Reduces P ∧
    m < #P ∧ gap P = x}

theorem arbitrarily_large (m : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ x ∈ attainable m, x < thirdRate+ε := by
  obtain ⟨t,s⟩ := exists_nat_gt (max ((m:ℝ)+4) (3/ε))
  obtain ⟨v,f⟩ := max_lt_iff.mp s
  have u : m+4 < t := by exact_mod_cast v
  have z : 4 ≤ t := by omega
  have y : 0 < (t:ℝ) := by linarith
  obtain ⟨P,h⟩ := models t
  have c := h.2.1
  rw [card_range] at c
  have i : 2*t < 2^(2*t) := Nat.lt_two_pow_self
  have n : 0 < #P := by omega
  obtain ⟨D,L,d⟩ := products h t
  have j := product_size d n
  refine ⟨gap L,⟨range (2*t+t),L,⟨0,mem_range.mpr (by omega)⟩,
    d.2.1,d.2.2.2.1,by omega,rfl⟩,?_⟩
  have b := h.approach n
  rw [card_range] at b
  have k : (t:ℝ) ≤ 2^(2*t) := by exact_mod_cast (show t ≤ 2^(2*t) by omega)
  have a := one_div_le_one_div_of_le y k
  have q : (3:ℝ)/t < ε := (div_lt_iff₀ y).mpr (by rw [mul_comm];exact (div_lt_iff₀ e).mp f)
  rw [show (3:ℝ)/t = 1/t + 2/t by ring] at q
  linarith only [b,a,product_gap h n d z,q]

theorem optimal (m : ℕ) : IsGLB (attainable m) thirdRate := by
  constructor
  · rintro _ ⟨V,P,v,p,r,k,rfl⟩
    exact (strict_increasing p r v (by omega)).le
  intro x g
  by_contra! t
  obtain ⟨y,v,h⟩ := arbitrarily_large m (sub_pos.mpr t)
  linarith only [g v,h]

theorem limit (m : ℕ) : sInf (attainable m) = 1+lg 3/2 := (optimal m).sInf_eq


end Frankl.Avoidance
