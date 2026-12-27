module

public import Frankl.TriangleAverage

/-!
# Weighted comparison with an extended mean-distance interval
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle.Price
open SignalMean

variable (P : Price)

lemma quadratic {M N y u R₁ : ℝ} (hy : 0 ≤ y) (hN : 0 ≤ N)
    (hu : u ≤ R₁) (hr : P.r ≤ R₁)
    (h : 2*M^2 ≤ (2-P.t*P.r)*y*M + P.t*u*y^2 + (2+P.t*P.r)*y*N) :
    (2+P.t*P.r)*(M-N) ≤ (2+P.t*R₁)*y := by
  have hk := P.scale_pos
  have hs := mul_nonneg (mul_nonneg P.ht.le (sub_nonneg.mpr hr)) hy
  rcases le_or_gt M y with hm|hm
  · have h0 := mul_le_mul_of_nonneg_left (show M-N ≤ y by linarith only [hN,hm]) hk.le
    linarith only [h0,hs]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu P.ht.le) (sq_nonneg y)
  rcases hy.eq_or_lt with hz|hz
  · rw [← hz] at hm h
    linarith only [h,pow_pos hm 2]
  apply le_of_mul_le_mul_right _ hz
  linarith only [h,h1,sq_nonneg (M-y)]

variable {I J : Type*} [Fintype I] [Fintype J]
  {w : I → ℝ} {d : I → I → ℝ} {y R₁ : ℝ}

theorem signed (F : Frame J d P.V) (hw : Law w) (hy : 0 ≤ y)
    (hd : ∀ i j, 0 ≤ d i j) (hl : ∀ i j, d i j < 2*P.m)
    (ht : ∀ i j k, d i j ≤ d j k+d k i)
    (hmu : P.m ≤ pair w d) (hu : pair w d ≤ R₁) (hr : P.r ≤ R₁)
    (tested : P.Tested d y) :
    (2+P.t*P.r)*(pair w (fun i j => (d i j)^2)-P.C*pair w d) ≤ (2+P.t*R₁)*y := by
  rw [← P.pair_difference]
  exact P.quadratic hy (pair_nonneg hw (fun i j => P.n_pos (hd i j))) hu hr
    (P.averaged F hw hy hd hl ht hmu tested)

theorem extended {B B' Γ a : ℝ} (F : Frame J d P.V) (hw : Law w)
    (hB : 0 < B) (hb : 0 < B') (hΓ : 0 ≤ Γ+a)
    (hprice : B'*(2+P.t*R₁) ≤ B*(2+P.t*P.r))
    (hd : ∀ i j, 0 ≤ d i j) (hl : ∀ i j, d i j < 2*P.m)
    (ht : ∀ i j k, d i j ≤ d j k+d k i)
    (hmu : P.m ≤ pair w d) (hu : pair w d ≤ R₁) (hr : P.r ≤ R₁)
    (tested : P.Tested d ((Γ+a)/B)) :
    B' * pair w (fun i j => (d i j)^2) - Γ ≤ B'*P.C*pair w d + a := by
  have hy := div_nonneg hΓ hB.le
  have h := P.signed F hw hy hd hl ht hmu hu hr tested
  have h₁ := mul_le_mul_of_nonneg_left h hb.le
  have h₂ := mul_le_mul_of_nonneg_right hprice hy
  have h₃ : B*((Γ+a)/B) = Γ+a := mul_div_cancel₀ _ hB.ne'
  apply le_of_mul_le_mul_left _ P.scale_pos
  linarith only [h₁,h₂,congrArg (fun x => (2+P.t*P.r)*x) h₃]

end Frankl.Triangle.Price
