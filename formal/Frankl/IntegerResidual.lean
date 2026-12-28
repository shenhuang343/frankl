module

public import Frankl.DegreeWindow

/-!
# Rounding an integer residual between two adjacent affine bounds
-/

@[expose] public section
namespace Frankl.DegreeBound
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def fracVar (l : ℝ) := Int.fract l * (1 - Int.fract l)
noncomputable def tilt (l : ℝ) := 1 - 2 * Int.fract l
noncomputable def stepAt (l t : ℝ) :=
  if t ≤ (⌊l⌋ : ℝ) then -Int.fract l else 1 - Int.fract l

lemma fracVar_range (l : ℝ) : 0 ≤ fracVar l ∧ fracVar l ≤ 1 := by
  have b := Int.fract_nonneg l
  have u := (Int.fract_lt_one l).le
  refine ⟨mul_nonneg b (sub_nonneg.mpr u),?_⟩
  unfold fracVar
  nlinarith only [u,sq_nonneg (Int.fract l)]

lemma tilt_abs (l : ℝ) : |tilt l| ≤ 1 := by
  rw [tilt,abs_le]
  constructor <;> linarith only [Int.fract_nonneg l,Int.fract_lt_one l]

lemma stepAt_abs (l t : ℝ) : |stepAt l t| ≤ 1 := by
  rw [stepAt,abs_le]
  split <;> constructor <;> linarith only [Int.fract_nonneg l,Int.fract_lt_one l]

lemma stepAt_integer (l t : ℝ) (it : ∃ m : ℤ, t = m) :
    fracVar l + tilt l * (t-l) ≤ 2 * stepAt l t * (t-l) - stepAt l t ^ 2 := by
  obtain ⟨m,rfl⟩ := it
  unfold stepAt fracVar tilt
  split
  next q => linarith only [q,Int.floor_add_fract l]
  next q =>
    have d : ⌊l⌋ < m := by exact_mod_cast lt_of_not_ge q
    have u : (⌊l⌋ : ℝ) + 1 ≤ m := by exact_mod_cast (show ⌊l⌋+1 ≤ m by omega)
    linarith only [u,Int.floor_add_fract l]

noncomputable def errCoeff (l M : ℝ) := tilt l / M
noncomputable def errConst (l M : ℝ) := fracVar l / M - errCoeff l M * l
noncomputable def perturb (l M t : ℝ) := stepAt l t / M

lemma errCoeff_abs (l : ℝ) {D M : ℝ} (d : 0 < D) (g : D ≤ M) :
    |errCoeff l M| ≤ 1 / D := by
  rw [errCoeff,abs_div,abs_of_pos (d.trans_le g)]
  exact div_le_div₀ (by norm_num) (tilt_abs l) d g

lemma errConst_abs {l u D M : ℝ} (d : 0 < D) (g : D ≤ M) (q : |l| ≤ u) :
    |errConst l M| ≤ (u+1) / D := by
  have y : |fracVar l / M| ≤ 1 / D := by
    rw [abs_div,abs_of_pos (d.trans_le g),abs_of_nonneg (fracVar_range l).1]
    exact div_le_div₀ (by norm_num) (fracVar_range l).2 d g
  have z : |errCoeff l M * l| ≤ 1 / D * u := by
    rw [abs_mul]
    exact mul_le_mul (errCoeff_abs l d g) q (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans ?_
  linarith only [y,z,show (u+1) / D = 1 / D * u + 1 / D by ring]

lemma perturb_abs (l t : ℝ) {M : ℝ} (m : 0 < M) :
    |perturb l M t| ≤ 1 / M := by
  rw [perturb,abs_div,abs_of_pos m]
  exact div_le_div_of_nonneg_right (stepAt_abs l t) m.le

lemma perturb_bound (l t : ℝ) {M : ℝ} (m : 0 < M) (it : ∃ n : ℤ, t = n) :
    errConst l M + errCoeff l M*t ≤
      2*perturb l M t*(t-l) - M*perturb l M t^2 := by
  unfold errConst errCoeff perturb
  field_simp
  linarith only [stepAt_integer l t it]



lemma residual_error {M S w η : ℝ} (m : 1 ≤ M) (b : |S-w| ≤ (3/2) * M)
    (q : |η| ≤ 1 / M) :
    |2*(S-w)*η-η^2| ≤ 4 := by
  have u : |η| ≤ 1 := q.trans (one_div_le_one_div_of_le (by norm_num) m |>.trans (by norm_num))
  have g : |2*(S-w)*η| ≤ 3 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have t := mul_le_mul b q (abs_nonneg _) (by linarith : 0 ≤ 3 / 2 * M)
    rw [show 3 / 2 * M * (1/M) = 3 / 2 by field_simp [show 0 < M by linarith]] at t
    linarith only [t]
  have y : |η^2| ≤ 1 := by rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) u
  exact (abs_sub _ _).trans (by linarith only [g,y])

lemma star_budget {M D S w l j J t : ℝ} (m : 1 ≤ M) (b : |S-w| ≤ (3/2) * M)
    (e : M = D+j) (f : l = M*w-j*S) (it : ∃ n : ℤ, t = n) :
    let c := w + perturb l M t
    (2*w*S-w^2)*J - D*w^2 + errConst l M + (2*w+errCoeff l M)*t - 4*|J-j| ≤
      2*c*(J*S+t)-(D+J)*c^2 := by
  have p : 0 < M := by linarith
  have v := perturb_bound l t p it
  have y := residual_error m b (perturb_abs l t p)
  have h := mul_le_mul_of_nonneg_left y (abs_nonneg (J-j))
  rw [← abs_mul] at h
  dsimp only
  generalize perturb l M t = η at *
  have u := (abs_le.mp h).1
  rw [f,e] at v ⊢
  linarith only [v,u]


end Frankl.DegreeBound
