module
public import Frankl.GoldenLogs

/-!
# Enclosures for the tangent and the diagonal remainder coefficient
-/
@[expose] public section
noncomputable section
namespace Frankl.Golden
open Set Real SevenRolle SignalChain

theorem location : 0 < t ∧ t < r := by
  unfold t
  constructor
  · norm_num
  · linarith only [bracket.1]

private lemma products (x : ℝ) (hx : 0 ≤ x) :
    0.38196601125010515179541316*x ≤ δ*x ∧
    δ*x ≤ 0.38196601125010515179541317*x := by
  unfold δ
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [bracket.2]) hx,
    mul_le_mul_of_nonneg_right (by linarith only [bracket.1]) hx⟩

theorem tangent_value :
    0.0030386873679160153159397 ≤ F t ∧
    F t ≤ 0.0030386873679160153159398 := by
  have u := location.1
  have v := location.2.trans root_range.2
  obtain ⟨m,n⟩ := products (t*binEntropy t) (mul_nonneg u.le (binEntropy_nonneg u.le v.le))
  unfold F
  rw [diagonal_formula ⟨u,v⟩]
  obtain ⟨a,b⟩ := log_t
  obtain ⟨c,d⟩ := log_left
  obtain ⟨e,f⟩ := log_right
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,t] at m n a b c d e f ⊢
  constructor <;> linarith only [a,b,c,d,e,f,m,n]

theorem tangent_deriv :
    -0.0259751461394371747867981 ≤ G t ∧
    G t ≤ -0.0259751461394371747867980 := by
  have u := location.1
  have v := location.2.trans root_range.2
  obtain ⟨a,b⟩ := log_t
  obtain ⟨c,d⟩ := log_left
  obtain ⟨e,f⟩ := log_right
  have p : 0 ≤ b₁ t := by unfold b₁; linarith only [c,b]
  obtain ⟨m,n⟩ := products (binEntropy t+t*b₁ t)
    (add_nonneg (binEntropy_nonneg u.le v.le) (mul_nonneg u.le p))
  unfold G d₁
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,b₁,t] at m n a b c d e f ⊢
  constructor <;> linarith only [a,b,c,d,e,f,m,n]

theorem masses :
    0.0034083223646698632946983 ≤ mass r t ∧
    mass r t ≤ 0.0034083223646698632946984 ∧
    -0.0291348404075304210618210 ≤ mass₁ r t ∧
    mass₁ r t ≤ -0.0291348404075304210618209 := by
  unfold mass mass₁ t
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [root_rel,bracket.1,bracket.2]

def value : ℝ := F t / mass r t
def slope : ℝ := (G t-mass₁ r t*value) / mass r t
def coeff : ℝ := 0.891549285189268902

theorem pos_mass : 0 < mass r t := by linarith only [masses.1]

theorem value_bounds : 0.89154928518926890284 ≤ value ∧ value ≤ 0.89154928518926890285 := by
  unfold value
  rw [le_div_iff₀ pos_mass,div_le_iff₀ pos_mass]
  constructor <;> linarith only [tangent_value.1,tangent_value.2,masses.1,masses.2.1]

theorem slope_bounds : 0 ≤ slope ∧ slope ≤ 0.0000000000000000016 := by
  have p : 0 ≤ value := by linarith only [value_bounds.1]
  have lo := mul_le_mul_of_nonneg_right masses.2.2.1 p
  have hi := mul_le_mul_of_nonneg_right masses.2.2.2 p
  unfold slope
  rw [le_div_iff₀ pos_mass,div_le_iff₀ pos_mass]
  constructor <;> linarith only [lo,hi,tangent_deriv.1,tangent_deriv.2,
    value_bounds.1,value_bounds.2,masses.1]

theorem remainder {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    coeff * mass r x ≤ F x := by
  let a := value-slope*t
  have h : a+slope*t=value := sub_add_cancel _ _
  have p : F t=mass r t*(a+slope*t) := by
    rw [h,value,mul_div_cancel₀ _ pos_mass.ne']
  have q : G t=mass₁ r t*(a+slope*t)+mass r t*slope := by
    rw [h,slope,mul_div_cancel₀ _ pos_mass.ne']
    ring
  have m : coeff ≤ a := by
    unfold a coeff
    have s := slope_bounds.2
    have k := value_bounds.1
    unfold t
    linarith only [s,k]
  have k := m.trans (le_add_of_nonneg_right (mul_nonneg slope_bounds.1 hx.1))
  have y : 0 ≤ mass r x := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (sub_nonneg.mpr hx.2)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left k y).trans (bound location.1 location.2 p q hx)

theorem coefficient_upper {c : ℝ} (h : ∀ x ∈ Icc (0:ℝ) 1, c*mass r x ≤ F x) :
    c < 0.891549285189268903 := by
  have j : c ≤ value := (le_div_iff₀ pos_mass).mpr
    (h _ ⟨location.1.le,(location.2.trans root_range.2).le⟩)
  linarith only [j,value_bounds.2]

end Frankl.Golden
