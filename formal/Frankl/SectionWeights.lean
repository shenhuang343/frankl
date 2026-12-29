module

public import Frankl.SectionGap

/-!
# The two slopes and a cubic comparison for small directions
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t d q y z : ℝ}

noncomputable def weight (x : ℝ) := min 360 (max (114+560*x) (-36+960*x))

lemma weight_mono : Monotone weight := by
  intro a b u
  exact min_le_min le_rfl (max_le_max (by linarith only [u]) (by linarith only [u]))

lemma weight_floor (l : 11/40 ≤ h) : 268 ≤ weight h := by
  refine le_min (by norm_num) (le_max_of_le_left ?_)
  linarith only [l]

lemma weight_low (l : h ≤ 3/8) : weight h = 114+560*h := by
  rw [weight,max_eq_left (by linarith only [l]),min_eq_right (by linarith only [l])]

lemma weight_middle (l : 3/8 ≤ h) (u : h ≤ 33/80) : weight h = -36+960*h := by
  rw [weight,max_eq_right (by linarith only [l]),min_eq_right (by linarith only [u])]

lemma weight_high (l : 33/80 ≤ h) : weight h = 360 := by
  exact min_eq_left (le_max_of_le_right (by linarith only [l]))

lemma middle_remainder (l : 3/8 ≤ h) (u : h ≤ 2/3) :
    weight h - 560*h ≤ 129 ∧
    747/80 ≤ 2*h*(205-280*h)-(weight h-560*h)/2 := by
  rcases le_total h (33/80) with b|b
  · rw [weight_middle l b]
    constructor
    · linarith only [b]
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr b),b]
  rw [weight_high b]
  constructor
  · linarith only [b]
  linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr u),b]

lemma cubic (n : 0 ≤ d) : 0 < 747/80-129*d+(384+448*d)*d^2 := by
  linarith only [mul_nonneg n (sq_nonneg (d-1/8)),sq_nonneg (124*d-17)]

lemma root_gap (l : 11/40 ≤ h) (u : h ≤ 2/3) (n : 0 ≤ d) :
    0 < (1-h)*(2*h*(205-280*h)-(weight h-560*h)/2-(weight h-560*h)*d)
      + (345-280*h+280*d)*d^2 := by
  have p : 0 < 1-h := by linarith only [u]
  rcases le_total h (3/8) with a|a
  · rw [weight_low a]
    have q : 12 ≤ 2*h*(205-280*h)-57 := by
      linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr a),l]
    have r : 360*(1-h) ≤ 345-280*h+280*d := by linarith only [l,n]
    have b : 0 < 12-114*d+360*d^2 := by linarith only [sq_nonneg (120*d-19)]
    linarith only [mul_pos p b,mul_le_mul_of_nonneg_left q p.le,
      mul_le_mul_of_nonneg_right r (sq_nonneg d)]
  have r : (1-h)*(384+448*d) ≤ 345-280*h+280*d := by
    linarith only [a,mul_nonneg (sub_nonneg.mpr a) n]
  obtain ⟨m,e⟩ := middle_remainder a u
  linarith only [mul_pos p (cubic n),mul_le_mul_of_nonneg_left e p.le,
    mul_le_mul_of_nonneg_right m (mul_nonneg p.le n),
    mul_le_mul_of_nonneg_right r (sq_nonneg d)]

def basic (h s d y : ℝ) := (205-280*h)*s + 35*y - 140*d + 280*d^2

structure Deficit (h s d y q : ℝ) : Prop where
  regular : basic h s d y ≤ (q-560*h)*(1-h)
  raised : basic h s d y + (15-200*(h-d))*d ≤ (q-560*h)*(1-h)
  least : 268*s+(92-480*(h-d))*d ≤ q*(1-h)
  gain : (275-280*h)*s+70*d+(15-200*(h-d))*d ≤ (q-280*h)*(1-h)
  proper : d < 1/2

lemma tiny_direction (l : 11/40 ≤ h) (u : h ≤ 2/3)
    (k : Shape h s t d) (a : Admissible (2*d) y)
    (g : 4*h*(1-h)+y/4-d+2*d^2 ≤ s+2*t) (v : d ≤ 1/6) :
    (weight h-560*h)*(1-h) < basic h s d y := by
  have b := a.small (by linarith only [v])
  have e : 2*h*(1-h)+d^2 ≤ (1/2+d)*s := by linarith only [k.max_bound,g,b]
  have c : 0 ≤ 205-280*h := by linarith only [u]
  have j : 0 ≤ 1/2+d := by linarith only [k.nonneg]
  apply lt_of_mul_lt_mul_right _ j
  unfold basic
  linarith only [root_gap l u k.nonneg,mul_le_mul_of_nonneg_left e c,
    mul_le_mul_of_nonneg_right b j]

end Frankl.DeepFC
