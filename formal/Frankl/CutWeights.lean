module

public import Frankl.ShadowCriterion

/-!
# Weights at an arbitrary nonnegative truncation
-/

@[expose] public section
namespace Frankl.Truncation
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

noncomputable section

variable {t : ℝ}

def cut (A : CubeFamily α) (t : ℝ) (Y : Finset α) := max (w A Y-t) 0
def paid (A : CubeFamily α) (t : ℝ) (Y : Finset α) := min (w A Y) (max (2*w A Y-t) 0)
def capped (A : CubeFamily α) (t : ℝ) (Y : Finset α) := min (w A Y) t

lemma paid_nonneg (A : CubeFamily α) (t : ℝ) (Y : Finset α) : 0 ≤ paid A t Y :=
  le_min (Classes.nonneg _ _) (le_max_right ..)

lemma paid_decreases (c : Closed A) (t : ℝ) (Y : Finset α) (i : α) :
    paid A t (insert i Y) ≤ paid A t Y :=
  min_le_min (decreases c Y i) (max_le_max
    (by linarith only [decreases c Y i]) le_rfl)

lemma paid_zero (t : ℝ) (z : w A Y = 0) : paid A t Y = 0 := by
  rw [paid,z,min_eq_left (le_max_right ..)]

lemma cut_zero (ht : 0 ≤ t) (z : w A Y = 0) : cut A t Y = 0 := by
  rw [cut,z,max_eq_right (by linarith)]

lemma paid_value (x : X ∈ A) (g : Y ∈ gens A X) (t : ℝ) :
    paid A t Y = tau (t*#(gens A X)) / #(gens A X) := by
  have p : 0 < (#(gens A X):ℝ) := by exact_mod_cast gen_pos A X
  rw [paid,value x g,tau,eq_div_iff p.ne',min_mul_of_nonneg _ _ p.le,
    max_mul_of_nonneg _ _ p.le,sub_mul,mul_assoc,div_mul_cancel₀ _ p.ne',zero_mul,mul_one]

lemma cut_value (x : X ∈ A) (g : Y ∈ gens A X) (t : ℝ) :
    cut A t Y = max (1-t*#(gens A X)) 0 / #(gens A X) := by
  have p : 0 < (#(gens A X):ℝ) := by exact_mod_cast gen_pos A X
  rw [cut,value x g,eq_div_iff p.ne',max_mul_of_nonneg _ _ p.le,sub_mul,
    div_mul_cancel₀ _ p.ne',zero_mul]

lemma cap_mass (x : X ∈ A) (t : ℝ) :
    ∑ Y ∈ gens A X, capped A t Y = min 1 (t*#(gens A X)) := by
  have p : 0 < (#(gens A X):ℝ) := by exact_mod_cast gen_pos A X
  unfold capped
  rw [sum_congr rfl (fun _ g => congrArg (fun a : ℝ => min a t) (value x g) :
    ∀ y ∈ gens A X, capped A t y = min (1/#(gens A X):ℝ) t),sum_const,nsmul_eq_mul,
    mul_comm,min_mul_of_nonneg _ _ p.le,div_mul_cancel₀ _ p.ne']

lemma combine (A : CubeFamily α) (t : ℝ) (y : Finset α) :
    cut A t y + capped A t y = w A y := by
  rcases le_total (w A y) t with h|h
  · rw [cut,capped,max_eq_right (sub_nonpos.mpr h),min_eq_left h,zero_add]
  rw [cut,capped,max_eq_left (sub_nonneg.mpr h),min_eq_right h,sub_add_cancel]

end

end Frankl.Truncation
