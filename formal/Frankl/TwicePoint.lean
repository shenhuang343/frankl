module

public import Frankl.DegreeCorrection

/-!
# A point contribution with a common scale for the two degree classes
-/

@[expose] public section
namespace Frankl.TwoRounds
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def coeff (l j M F b g : ℝ) :=
  (2*F-M+g)*tilt l+b*j+g*l

noncomputable def fixedPay (l j M F b g : ℝ) :=
  (2*F-M+g)*fracVar l-coeff l j M F b g*l

variable {l j M F b g t : ℝ}

lemma step_square (l t : ℝ) : stepAt l t ^2 = fracVar l + tilt l*stepAt l t := by
  unfold stepAt fracVar tilt
  split <;> ring

lemma step_residue (l t : ℝ) : ∃ m : ℤ, stepAt l t + l = m := by
  unfold stepAt
  split
  · exact ⟨⌊l⌋,by linarith only [Int.floor_add_fract l]⟩
  exact ⟨⌊l⌋+1,by push_cast;linarith only [Int.floor_add_fract l]⟩

lemma step_slack (l t : ℝ) (it : ∃ m : ℤ, t = m) :
    (2*stepAt l t - tilt l)*(t-l-stepAt l t) = |t-l-stepAt l t| := by
  obtain ⟨m,rfl⟩ := it
  unfold stepAt tilt
  split
  next w =>
    rw [abs_of_nonpos (by linarith only [w,Int.floor_add_fract l] :
      (m:ℝ)-l- -Int.fract l ≤ 0)]
    ring
  next w =>
    have a : ⌊l⌋ < m := by exact_mod_cast lt_of_not_ge w
    have e : (⌊l⌋:ℝ)+1 ≤ m := by exact_mod_cast (show ⌊l⌋+1 ≤ m by omega)
    rw [abs_of_nonneg (by linarith only [e,Int.floor_add_fract l] :
      0 ≤ (m:ℝ)-l-(1-Int.fract l))]
    ring

lemma coeff_range (a : |M-F| ≤ j) (w : |b| ≤ 1) (z : |g| ≤ 2)
    (u : |l| ≤ j) (r : 4*j+2 ≤ F) :
    |(M-F-g/2)*tilt l-(b*j+g*l)| ≤ F+g/2 := by
  have y := (abs_nonneg l).trans u
  have e : |(M-F-g/2)*tilt l| ≤ j+1 := by
    rw [abs_mul]
    have i := abs_sub (M-F) (g/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at i
    have s : |M-F-g/2| ≤ j+1 := by linarith only [a,i,z]
    simpa using mul_le_mul s (tilt_abs l) (abs_nonneg _) (by linarith : 0 ≤ j+1)
  have v := abs_add_le (b*j) (g*l)
  rw [abs_mul,abs_mul,abs_of_nonneg y] at v
  have q := mul_le_mul_of_nonneg_right w y
  have h := mul_le_mul z u (abs_nonneg _) (by norm_num)
  exact (abs_sub _ _).trans (by linarith only [e,r,q,h,v,(abs_le.mp z).1])

lemma point_linear (a : |M-F| ≤ j) (w : |b| ≤ 1) (z : |g| ≤ 2)
    (u : |l| ≤ j) (r : 4*j+2 ≤ F) (it : ∃ m : ℤ, t = m) :
    let y := stepAt l t
    fixedPay l j M F b g + coeff l j M F b g*t ≤
      2*F*y*(t-l) - M*y^2 + (b*j+g*t)*y := by
  have h := mul_le_mul_of_nonneg_right (coeff_range a w z u r) (abs_nonneg (t-l-stepAt l t))
  rw [← abs_mul,← step_slack l t it] at h
  dsimp only [fixedPay,coeff]
  linarith only [(abs_le.mp h).1,congrArg (fun x => (2*F-M+g)*x) (step_square l t)]



noncomputable def linearCost (l j M F b g : ℝ) := coeff l j M F b g/F^2
noncomputable def linearGain (l j M F b g : ℝ) := fixedPay l j M F b g/F^2

lemma point_budget {J S D x : ℝ}
    (p : 1 ≤ F) (a : |D+j-F| ≤ j) (w : |b| ≤ 1) (z : |g| ≤ 2)
    (u : |l| ≤ j) (r : 4*j+2 ≤ F) (it : ∃ m : ℤ, t = m)
    (e : l = (D+j)*x-j*S) (h : |S-x| ≤ 3/2*F) :
    let y := stepAt l t
    let c := x+y/F
    (2*x*S-x^2)*J-D*x^2+linearGain l j (D+j) F b g+
      (2*x+linearCost l j (D+j) F b g)*t-5*|J-j| ≤
        2*c*(J*S+t)-(D+J)*c^2+(b*J+g*t)*y/F^2 := by
  have d : 0 < F := by linarith
  have i := point_linear a w z u r it
  have y := residual_error p h (perturb_abs l t d)
  have o : |b * stepAt l t / F^2| ≤ 1 := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg F)]
    exact div_le_one_of_le₀ (by
      have c := mul_le_mul w (stepAt_abs l t) (abs_nonneg _) (by norm_num)
      nlinarith only [c,p]) (sq_nonneg _)
  have c : |2*(S-x)*perturb l F t-perturb l F t^2 + b * stepAt l t / F^2| ≤ 5 :=
    (abs_add_le _ _).trans (by linarith only [y,o])
  have s := mul_le_mul_of_nonneg_left c (abs_nonneg (J-j))
  rw [← abs_mul] at s
  have f := (abs_le.mp s).1
  dsimp only [linearGain,linearCost,perturb] at i f ⊢
  generalize stepAt l t = Y at *
  field_simp at f ⊢
  rw [e] at i ⊢
  linarith only [i,f]


end Frankl.TwoRounds
