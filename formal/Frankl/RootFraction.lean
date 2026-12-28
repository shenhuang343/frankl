module

public import Frankl.IntegerResidual

/-!
# The optimal shift cannot make both required neighborhood counts integral
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r a h : ℕ} {z : ℝ}

lemma scaled_root_integral (p : 0 < r) {m n : ℤ}
    (u : (r:ℝ)*z = m) (v : (r+1:ℝ)*z^2 = n) : ∃ w : ℤ, z = w := by
  have y : z^2 = ((m^2 - (r-1:ℤ)*n : ℤ) : ℝ) := by
    push_cast
    rw [← u,← v]
    ring
  have g : (m:ℝ)^2 = (r:ℝ)^2 * ((m^2 - (r-1:ℤ)*n : ℤ) : ℝ) := by
    rw [← y,← u,mul_pow]
  have b : (r:ℤ)^2 ∣ m^2 := ⟨m^2-((r:ℤ)-1)*n,by exact_mod_cast g⟩
  obtain ⟨w,hw⟩ := (Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp b
  refine ⟨w,mul_left_cancel₀ (show (r:ℝ) ≠ 0 by positivity) ?_⟩
  rw [u,hw]
  push_cast
  rfl

lemma zero_variance {l : ℝ} (v : fracVar l = 0) : ∃ m : ℤ, l = m := by
  have t := Int.fract_lt_one l
  have e := (mul_eq_zero.mp v).resolve_right (sub_pos.mpr t).ne'
  exact ⟨⌊l⌋,by linarith only [Int.floor_add_fract l,e]⟩

lemma nonintegral_counts (p : 0 < r) (g : (a:ℝ) < (r+1:ℝ)*z)
    (q : (r+1:ℝ)*z < a+1) (e : room r a h z = 0) :
    0 < fracVar (h*z) ∨ 0 < fracVar (a+1-((r:ℝ)-h)*z) := by
  by_contra! j
  obtain ⟨x,hx⟩ := zero_variance (le_antisymm j.1 (fracVar_range _).1)
  obtain ⟨y,hy⟩ := zero_variance (le_antisymm j.2 (fracVar_range _).1)
  let m : ℤ := x + a + 1 - y
  let n : ℤ := (a:ℤ)*(a+1)-(a*m+x)
  have v : (r:ℝ)*z = m := by
    unfold m
    push_cast
    linarith only [hx,hy]
  have b : (r+1:ℝ)*z^2 = n := by
    unfold room at e
    unfold n
    push_cast
    rw [← v]
    linarith only [hx,e]
  obtain ⟨w,rfl⟩ := scaled_root_integral p v b
  have c : (a:ℤ) < ((r:ℤ)+1)*w := by exact_mod_cast g
  have d : ((r:ℤ)+1)*w < (a:ℤ)+1 := by exact_mod_cast q
  omega


end Frankl.DegreeBound
