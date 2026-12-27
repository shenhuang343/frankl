module

public import Frankl.TriangleDiameter

/-!
# Equifrequent columns and the unweighted comparison
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle.Diameter
open Distances Finset SignalMean

variable {I J : Type*} [Fintype I] [Fintype J]
    {V C B Γ a p : ℝ} {u : J → ℝ} {X : J → I → ℝ}

omit [Fintype I] in
lemma mean_energy (h : Columns u X p) (hV : p*(1-p) ≤ V) (s : Finset I) (w : I → ℝ) :
    energy w (dist u X) s ≤ V*(∑ i ∈ s, w i)^2 := by
  rw [dist_moment h]
  exact (sub_le_self _ (sum_nonneg fun i _ => mul_nonneg (h.nn i) (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_right hV (sq_nonneg _))

omit [Fintype I] in
lemma valid (h : Columns u X p) : (∀ i, dist u X i i = 0) ∧
    (∀ i j, 0 ≤ dist u X i j) ∧ (∀ i j, dist u X i j ≤ p) := by
  have nn (a : J) (i : I) : 0 ≤ X a i := by
    rcases h.bit a i with hi|hi <;> simp [hi]
  have u1 (a : J) (i : I) : X a i ≤ 1 := by
    rcases h.bit a i with hi|hi <;> simp [hi]
  refine ⟨fun i => sum_eq_zero fun a _ => ?_,
    fun i j => sum_nonneg fun a _ =>
      mul_nonneg (h.nn a) (mul_nonneg (nn a i) (sub_nonneg.mpr (u1 a j))), ?_⟩
  · rcases h.bit a i with hi|hi <;> simp [hi]
  intro i j
  rw [← h.freq i]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (nn a i) (sub_le_self 1 (nn a j))) (h.nn a)

theorem small_support (h : Columns u X p) (hV : p*(1-p) ≤ V)
    (hv : 0 < V) (hc : 0 ≤ C) (hb : 0 < B) (ha : 0 ≤ Γ+a)
    {w : I → ℝ} (hw : Law w)
    (pairs : ∀ i j, B*f C (dist u X i j) ≤ 2*(Γ+a))
    (triples : ∀ i j k, C < dist u X i j → C < dist u X i k → C < dist u X j k →
      ∃ t, 0 ≤ t ∧ B*V*(t^2+f C (dist u X i j)+f C (dist u X i k)+f C (dist u X j k)) ≤
        (2*V+C+2*t)*(Γ+a)) :
    B*pair w (fun i j => dist u X i j ^ 2) - Γ ≤ B*C*pair w (dist u X) + a := by
  classical
  let d := dist u X
  let U := (Γ+a)/B
  have hu : 0 ≤ U := div_nonneg ha hb.le
  have hz : B*U = Γ+a := mul_div_cancel₀ _ hb.ne'
  have hp (i j : I) : f C (d i j) ≤ 2*U := by
    apply le_of_mul_le_mul_left _ hb
    unfold d
    linarith only [pairs i j,hz]
  have ht (i j k : I) (_ : d i k ≤ d i j) (_ : d j k ≤ d i j)
      (he : C < d i k) (hg : C < d j k) (hd : U < V*(d i j-C)) :
      f C (d i k)+f C (d j k) ≤ 2*U := by
    have hd' : C < d i j := by
      have hs := pos_of_mul_pos_right (hu.trans_lt hd) hv.le
      exact sub_pos.mp hs
    obtain ⟨t,ht,h₁⟩ := triples i j k hd' he hg
    apply long_sides hv hc ht hd.le
    apply le_of_mul_le_mul_left _ hb
    unfold d
    linarith only [h₁,congrArg ((2*V+C+2*t) * ·) hz]
  have b := diameter_bound (dist_symm h) (valid h).1 (valid h).2.1
    hv hc hu (fun s v _ => mean_energy h hV s v) hp ht univ w hw.pos
  rw [hw.total,one_pow,mul_one] at b
  have he : energy w (fun i j => f C (dist u X i j)) univ =
      pair w (fun i j => dist u X i j ^ 2) - C*pair w (dist u X) := by
    change pair w (fun i j => f C (dist u X i j)) = _
    have hf : (fun i j => f C (dist u X i j)) =
        fun i j => dist u X i j ^ 2-C*dist u X i j := by
      funext
      unfold f
      ring
    rw [hf]
    simp only [pair,SignalMean.sub,SignalMean.mul]
  rw [he] at b
  linarith only [mul_le_mul_of_nonneg_left b hb.le,hz]

end Frankl.Triangle.Diameter
