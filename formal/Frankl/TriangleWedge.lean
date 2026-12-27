module

public import Frankl.TrianglePrice

/-!
# Pointwise bounds on the projected Gram correction

At a vertex the two incident lengths are d and e. The opposite side
is f. In the short-side case only one vertex can contribute.
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle.Price
open Real

variable (P : Price)

def z (x d : ℝ) := if P.V < d then √(P.h x d) else 0

def wedge (x d e f : ℝ) := 2*P.a/P.V * (P.z x d*P.z x e*proj P.V d e f)

def beta (f : ℝ) := P.a*(1-f/P.V)

def debit (x d e f : ℝ) :=
  2*P.a/P.V^2 * (√(P.h x d*P.h x e) * (P.V*(f-P.V)+(d-P.V)*(e-P.V)))

variable {d e f x y : ℝ}

lemma hp (x d : ℝ) : 0 ≤ P.h x d := le_max_right _ _

lemma zp (x d : ℝ) : 0 ≤ P.z x d := by
  unfold z
  split
  · exact sqrt_nonneg _
  exact le_rfl

lemma wedge_symm (x d e f : ℝ) : P.wedge x d e f = P.wedge x e d f := by
  unfold wedge proj
  ring

lemma wedge_zero (x d e f : ℝ) (he : e ≤ P.V) : P.wedge x d e f = 0 := by
  simp only [wedge,z,ite_eq_right (not_lt.mpr he),mul_zero,zero_mul]

lemma wedge_full (x d e f : ℝ) (hd : P.V < d) (he : P.V < e) :
    P.wedge x d e f = -P.debit x d e f := by
  have hV := P.hV
  unfold wedge z debit proj
  rw [ite_eq_left hd,ite_eq_left he,sqrt_mul (P.hp x d)]
  field_simp
  ring

lemma debit_mono (hd : P.V < d) (he : P.V < e) (hf : P.V < f)
    (hx : 0 ≤ x) (hy : x ≤ y) : P.debit x d e f ≤ P.debit y d e f := by
  have hk := div_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) P.ha) (sq_nonneg P.V)
  apply mul_le_mul_of_nonneg_left _ hk
  apply mul_le_mul_of_nonneg_right
  · exact sqrt_le_sqrt (mul_le_mul
      (P.h_mono (P.hV.trans hd).le hx hy) (P.h_mono (P.hV.trans he).le hx hy)
      (P.hp x _) (P.hp y _))
  exact add_nonneg (mul_nonneg P.hV.le (sub_nonneg.mpr hf.le))
    (mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr he.le))

lemma beta_bounds (hf : 0 ≤ f) (hv : f ≤ P.V) : 0 ≤ P.beta f ∧ P.beta f ≤ 1 := by
  have hu := (div_le_one P.hV).mpr hv
  have hl := div_nonneg hf P.hV.le
  exact ⟨mul_nonneg P.ha (sub_nonneg.mpr hu),
    (mul_le_of_le_one_right P.ha (sub_le_self 1 hl)).trans P.ha1⟩

lemma near_wedge (x d e f : ℝ) (hf : f ≤ P.V) :
    P.wedge x d e f ≤ P.beta f * (P.h x d + P.h x e) := by
  have hV := P.hV
  have h1 : 0 ≤ P.beta f*(P.h x d+P.h x e) :=
    mul_nonneg (mul_nonneg P.ha (sub_nonneg.mpr ((div_le_one hV).mpr hf)))
      (add_nonneg (P.hp x d) (P.hp x e))
  rcases lt_or_ge P.V d with hd|hd
  · rcases lt_or_ge P.V e with he|he
    · have hz : 2*(P.z x d*P.z x e) ≤ P.h x d + P.h x e := by
        unfold z
        rw [ite_eq_left hd,ite_eq_left he]
        nlinarith only [sq_nonneg (√(P.h x d)-√(P.h x e)),
          sq_sqrt (P.hp x d),sq_sqrt (P.hp x e)]
      have hk := mul_nonneg (P.zp x d) (P.zp x e)
      have hv : proj P.V d e f ≤ P.V-f :=
        sub_le_self _ (div_nonneg
          (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hd.le) (sub_nonpos.mpr he.le))
          hV.le)
      have ha := div_nonneg P.ha hV.le
      calc
        _ ≤ 2*P.a/P.V*(P.z x d*P.z x e * (P.V-f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hk)
            (div_nonneg (by linarith only [P.ha]) hV.le)
        _ = P.a/P.V*((2*(P.z x d*P.z x e))*(P.V-f)) := by ring
        _ ≤ P.a/P.V*((P.h x d + P.h x e)*(P.V-f)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hf)) ha
        _ = _ := by
          unfold beta
          field_simp
    rw [P.wedge_zero _ _ _ _ he]
    exact h1
  rw [P.wedge_symm,P.wedge_zero _ _ _ _ hd]
  exact h1

end Frankl.Triangle.Price
