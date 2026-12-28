module

public import Frankl.ThirdModel

/-!
# Sharp constant for one-third up-closure density
-/

@[expose] public section
namespace Frankl.ClassAverage
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def gap (P : CubeFamily α) := mass P / #P - lg #P/2

noncomputable def thirdRate := 1+lg 3/2

def gaps : Set ℝ :=
  {x | ∃ (V : Finset ℕ) (P : CubeFamily ℕ), P ⊆ V.powerset ∧ Joined P ∧
    0 < #P ∧ 3*#(cone V P) ≤ 2^#V ∧ gap P = x}

lemma strict_third {m w : ℕ} (p : 0 < m)
    (l : (m:ℝ) * (lg m / 2 + 1 + lg 3 / 2) ≤ w) :
    thirdRate < (w:ℝ)/m - lg m/2 := by
  have z : 0 < (m:ℝ) := by exact_mod_cast p
  rw [thirdRate,lt_sub_iff_add_lt,lt_div_iff₀ z]
  refine lt_of_le_of_ne (by linarith only [l]) ?_
  intro e
  unfold lg at e
  have t : log ((2:ℝ)^(2*w)) = log ((2:ℝ)^(2*m)*m^m*3^m) := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_pow]
    push_cast
    have := ln
    field_simp at e
    linarith only [e]
  have q : 2^(2*w) = 2^(2*m)*m^m*3^m :=
    by exact_mod_cast log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) t
  have d : 3 ∣ 2^(2*w) := by
    rw [q]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ p.ne') _
  exact (show ¬ (3:ℕ) ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow d)

theorem strict (p : P ⊆ V.powerset) (c : Joined P)
    (s : 3*#(cone V P) ≤ 2^#V) (pos : 0 < #P) : thirdRate < gap P := by
  have f := strict_third (w:=∑ X ∈ P, #X) pos (by
    rw [Nat.cast_sum]
    exact direct p c s pos)
  rwa [Nat.cast_sum] at f

omit [DecidableEq α] in
lemma Model.approach (h : Model V P) (m : 0 < #P) :
    gap P ≤ thirdRate+1/(2^#V) := by
  obtain ⟨_,s,w⟩ := h
  have x : 0 < (#P:ℝ) := by exact_mod_cast m
  have g : 3*(#P:ℝ)+1=2^#V := by exact_mod_cast s
  have u := log_tick (x:=3*#P) (by exact_mod_cast (show 3 ≤ 3*#P by omega))
  rw [g,log_dyadic,log_prod (by norm_num) x] at u
  have y : mass P / #P = (#V+2:ℝ)/2 := (div_eq_iff x.ne').mpr (by linarith only [w])
  rw [gap,y,thirdRate]
  linarith only [u]

theorem approximate {ε : ℝ} (e : 0 < ε) :
    ∃ x ∈ gaps, x < thirdRate+ε := by
  obtain ⟨t,d⟩ := exists_nat_gt (1/ε)
  have z : 0 < t := by exact_mod_cast (show (0:ℝ) < t by exact (by positivity : (0:ℝ) < 1/ε).trans d)
  obtain ⟨P,h⟩ := models t
  have v := h.2.1
  rw [card_range] at v
  have g : t < 2^(2*t) := by
    have : 2*t < 2^(2*t) := Nat.lt_two_pow_self
    omega
  have p : 0 < #P := by omega
  refine ⟨gap P,⟨range (2*t),P,h.1.1,h.1.closed,p,?_,rfl⟩,(h.approach p).trans_lt ?_⟩
  · rw [h.1.full,card_range]
    omega
  rw [card_range]
  have a : (t:ℝ) < 2^(2*t) := by exact_mod_cast g
  have b := (div_lt_iff₀ e).mp (d.trans a)
  exact add_lt_add_right ((div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm])) _

theorem infimum : IsGLB gaps thirdRate := by
  constructor
  · rintro _ ⟨V,P,p,c,n,s,rfl⟩
    exact (strict p c s n).le
  intro x g
  by_contra! t
  obtain ⟨y,v,h⟩ := approximate (sub_pos.mpr t)
  linarith only [g v,h]

theorem sharp : sInf gaps = 1+lg 3/2 := infimum.sInf_eq


end Frankl.ClassAverage
