module

public import Frankl.Distances
public import Frankl.TriangleMean

/-!
# Direct proof of the small-support comparison by diameter deletion

Use the given weights throughout. Either the diameter already bounds
the total energy, or both endpoint weights may be decreased together
until one of them vanishes. The induction works for every total mass.
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle.Diameter
open Distances Finset SignalMean

def f (C d : ℝ) := d*(d-C)

lemma small_side {C d e g U : ℝ} (he : 0 ≤ e) (hle : e ≤ C)
    (hg : 0 ≤ g) (hgd : g ≤ d) (hU : 0 ≤ U) (hp : f C d ≤ 2*U) :
    f C e + f C g ≤ 2*U := by
  have he' : f C e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr hle)
  apply (add_le_of_nonpos_left he').trans
  rcases le_or_gt g C with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr h)).trans
      (by linarith only [hU])
  exact (mul_le_mul hgd (sub_le_sub_right hgd C) (sub_nonneg.mpr h.le) (hg.trans hgd)).trans hp

lemma long_sides {V C d e g k U : ℝ} (hV : 0 < V) (hc : 0 ≤ C) (hk : 0 ≤ k)
    (hd : U ≤ V*(d-C))
    (h : V*(k^2+f C d+f C e+f C g) ≤ (2*V+C+2*k)*U) :
    f C e + f C g ≤ 2*U := by
  have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ C+2*k by linarith only [hc,hk])
  have h₂ := mul_nonneg hV.le (sq_nonneg (d-C-k))
  apply le_of_mul_le_mul_left _ hV
  unfold f at h ⊢
  linarith only [h,h₁,h₂]

variable {I : Type*} [DecidableEq I] {V C U : ℝ}

omit [DecidableEq I] in
lemma short_diameter {d : I → I → ℝ} (hn : ∀ i j, 0 ≤ d i j)
    {D : ℝ} (s : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i j, i ∈ s → j ∈ s → d i j ≤ D)
    (hV : 0 < V) (hU : 0 ≤ U)
    (hd : V*(D-C) ≤ U) (hm : energy w d s ≤ V*(∑ i ∈ s, w i)^2) :
    2*energy w (fun i j => f C (d i j)) s ≤ 2*U*(∑ i ∈ s, w i)^2 := by
  have hu := div_nonneg hU hV.le
  have h₀ : D-C ≤ U/V := (le_div_iff₀' hV).mpr hd
  have he : energy w (fun i j => f C (d i j)) s ≤ U/V*energy w d s := by
    unfold energy row
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm (U/V)]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [mul_left_comm (U/V),mul_comm (U/V)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((sub_le_sub_right (hb i j hi hj) C).trans h₀) (hn i j))
      (hw j)
  have a := he.trans (mul_le_mul_of_nonneg_left hm hu)
  rw [← mul_assoc,div_mul_cancel₀ _ hV.ne'] at a
  linarith only [a]

theorem diameter_bound {d : I → I → ℝ} (hs : ∀ i j, d i j = d j i)
    (hz : ∀ i, d i i = 0) (hn : ∀ i j, 0 ≤ d i j)
    (hV : 0 < V) (hc : 0 ≤ C) (hU : 0 ≤ U)
    (mean : ∀ s w, (∀ i, 0 ≤ w i) → energy w d s ≤ V*(∑ i ∈ s, w i)^2)
    (pairTest : ∀ i j, f C (d i j) ≤ 2*U)
    (tripleTest : ∀ i j k, d i k ≤ d i j → d j k ≤ d i j →
      C < d i k → C < d j k → U < V*(d i j-C) →
      f C (d i k) + f C (d j k) ≤ 2*U)
    (s : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2*energy w (fun i j => f C (d i j)) s ≤ 2*U*(∑ i ∈ s, w i)^2 := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · simp [he,energy]
    obtain ⟨⟨i,j⟩,hij,hmax⟩ := (s ×ˢ s).exists_max_image
      (fun x => d x.1 x.2) (he.product he)
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have hD (a b : I) (ha : a ∈ s) (hb : b ∈ s) : d a b ≤ d i j :=
      hmax (a,b) (mem_product.mpr ⟨ha,hb⟩)
    rcases le_or_gt (V*(d i j-C)) U with hl|hl
    · exact short_diameter hn s w hw hD hV hU hl (mean _ _ hw)
    have hne : i ≠ j := by
      intro h
      rw [h,hz] at hl
      linarith only [hl,hU,mul_nonneg hV.le hc]
    let D := fun a b => f C (d a b)
    have hsym (a b : I) : D a b = D b a := congrArg (f C) (hs a b)
    have hpair (k : I) (hk : k ∈ s) : D i k + D j k ≤ 2*U := by
      rcases le_or_gt (d i k) C with hi'|hi'
      · exact small_side (hn i k) hi' (hn j k) (hD j k hj hk) hU (pairTest i j)
      rcases le_or_gt (d j k) C with hj'|hj'
      · rw [add_comm]
        exact small_side (hn j k) hj' (hn i k) (hD i k hi hk) hU (pairTest i j)
      exact tripleTest i j k (hD i k hi hk) (hD j k hj hk) hi' hj' hl
    rcases le_total (w i) (w j) with h|h
    · exact pair_drop s hi hj hne w hw h D hsym hpair (ih _ (erase_ssubset hi))
    exact pair_drop s hj hi hne.symm w hw h D hsym
      (fun k hk => (add_comm ..).trans_le (hpair k hk)) (ih _ (erase_ssubset hj))

end Frankl.Triangle.Diameter
