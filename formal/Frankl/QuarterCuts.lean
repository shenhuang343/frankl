module

public import Frankl.QuarterBase

/-!
# Four truncations with a uniform gain on classes of all sizes
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def paid (t o : ℝ) := 3*min 1 t - (1-1/3*tau t)*o

noncomputable def mix (t o : ℝ) :=
  43*(3-o)+22*paid (2*t) o+26*paid t o+9*paid (t/2) o

variable {u o t k : ℝ}

lemma paid_small (h : u ≤ 1) : paid u o = 3*u-2/3*o := by
  unfold paid tau
  rw [min_eq_right h,min_eq_left (by linarith [le_max_left (2-u) (0:ℝ)] : (1:ℝ) ≤ max (2-u) 0)]
  ring

lemma paid_medium (a : 1 ≤ u) (b : u ≤ 2) :
    paid u o = 3-(1-(2-u)/3)*o := by
  unfold paid tau
  rw [min_eq_left a,max_eq_left (by linarith : (0:ℝ) ≤ 2-u),
    min_eq_right (by linarith : 2-u ≤ (1:ℝ))]
  ring

lemma paid_full (a : 2 ≤ u) : paid u o = 3-o := by
  unfold paid tau
  rw [min_eq_left (by linarith : 1 ≤ u),max_eq_right (by linarith : 2-u ≤ 0),
    min_eq_right zero_le_one]
  ring

lemma mix_small (b : t ≤ 1/2) (h : 2 ≤ k) (s : o ≤ k-3+4*t) :
    309-100*(k-1+t) ≤ mix t o := by
  unfold mix
  rw [paid_small (by linarith : 2*t ≤ 1),paid_small (by linarith : t ≤ 1),
    paid_small (by linarith : t/2 ≤ 1)]
  linarith only [h,s,b]

lemma mix_half (a : 1/2 ≤ t) (b : t ≤ 1) (h : 2 ≤ k) (s : o ≤ k-2+2*t) :
    309-100*(k-1+t) ≤ mix t o := by
  unfold mix
  rw [paid_medium (by linarith : 1 ≤ 2*t) (by linarith),paid_small b,
    paid_small (by linarith : t/2 ≤ 1)]
  have p := mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ 81+(44*t-22)/3 by linarith only [a])
  have q := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)
  have r := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  linarith only [p,q,r,h,a,b]

lemma mix_one (a : 1 ≤ t) (b : t ≤ 2) (h : 2 ≤ k) (s : o ≤ k-1+t) :
    309-100*(k-1+t) ≤ mix t o := by
  unfold mix
  rw [paid_full (by linarith : 2 ≤ 2*t),paid_medium a b,paid_small (by linarith : t/2 ≤ 1)]
  have p := mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ 100-3-26*(2-t)/3 by linarith only [a])
  have q := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)
  have r := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  linarith only [p,q,r,h,a,b]

lemma mix_two (a : 2 ≤ t) (h : 2 ≤ k) (s : o ≤ k+t/2) :
    309-100*(k-1+t) ≤ mix t o := by
  unfold mix
  rw [paid_full (by linarith : 2 ≤ 2*t),paid_full a]
  rcases le_total t 4 with b|b
  · rw [paid_medium (by linarith : 1 ≤ t/2) (by linarith)]
    have p := mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ 100-3*(2-t/2) by linarith only [a])
    have q := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)
    have r := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
    linarith only [p,q,r,h,a,b]
  rw [paid_full (by linarith : 2 ≤ t/2)]
  linarith only [s,b]


lemma mixture {n j d : ℕ} (s : j ≤ 2^n) (p : 0 < j) :
    309-100*(((d+2:ℕ):ℝ)-1+(j:ℝ)/2^(d+2)) ≤ mix ((j:ℝ)/2^(d+2)) (omissions j) := by
  have h : 2 ≤ ((d+2:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ d+2)
  rcases le_total ((j:ℝ)/2^(d+2)) (1/2) with a|a
  · apply mix_small a h
    rw [pow_add,show (4:ℝ)*(j/(2^d*2^2)) = j/2^d by ring]
    push_cast
    linarith only [MinimumShadow.line n j d s p]
  rcases le_total ((j:ℝ)/2^(d+2)) 1 with b|b
  · apply mix_half a b h
    rw [pow_succ,show (2:ℝ)*(j/(2^(d+1)*2)) = j/2^(d+1) by ring]
    have u := MinimumShadow.line n j (d+1) s p
    push_cast at u ⊢
    linarith only [u]
  rcases le_total ((j:ℝ)/2^(d+2)) 2 with c|c
  · exact mix_one b c h (MinimumShadow.line n j (d+2) s p)
  apply mix_two c h
  have u := MinimumShadow.line n j (d+2+1) s p
  rw [pow_succ,← div_div] at u
  push_cast at u ⊢
  linarith only [u]

lemma pay_height (c : Closed C) (p : C ⊆ V.powerset) (g : Expands #V #(domain C) 3)
    {T : ℝ} (z : Debited V C T (1/3)) (h : 0 ≤ t) :
    ∑ X ∈ C, paid (t*#(gens C X)) (omissions #(gens C X)) ≤ T := by
  have b := LevelGap.single c p g h
  have a := z t h
  unfold height at b
  unfold paid
  rw [sum_sub_distrib,← mul_sum]
  unfold unpaid at a
  linarith only [a,b]

lemma no_cut (c : Closed C) (p : C ⊆ V.powerset) (g : Expands #V #(domain C) 3)
    {T : ℝ} (z : Debited V C T (1/3)) :
    ∑ X ∈ C, (3-omissions #(gens C X)) ≤ T := by
  apply le_trans _ (pay_height c p g z (by norm_num : (0:ℝ) ≤ 1))
  refine sum_le_sum fun X _ => ?_
  have s : (1:ℝ) ≤ #(gens C X) := by exact_mod_cast (gen_pos C X)
  have u : 0 ≤ omissions #(gens C X) := by unfold omissions; positivity
  unfold paid
  rw [one_mul,min_eq_left s]
  linarith only [mul_nonneg u (tau_bounds (#(gens C X):ℝ)).1]


lemma paid_scaled (c : Closed C) (p : C ⊆ V.powerset) (g : Expands #V #(domain C) 3)
    {T : ℝ} (z : Debited V C T (1/3)) (h : 0 ≤ t) (d : ℕ) :
    ∑ X ∈ C, paid (t*(#(gens C X)/2^d)) (omissions #(gens C X)) ≤ T := by
  have k := pay_height c p g z (by positivity : 0 ≤ t/2^d)
  simp only [div_mul_eq_mul_div,← mul_div_assoc] at k ⊢
  exact k

lemma mixed_pay (c : Closed C) (p : C ⊆ V.powerset) (g : Expands #V #(domain C) 3)
    {T : ℝ} (z : Debited V C T (1/3)) (d : ℕ) :
    ∑ X ∈ C, mix (#(gens C X)/2^d) (omissions #(gens C X)) ≤ 100*T := by
  have u := paid_scaled c p g z (by norm_num : (0:ℝ) ≤ 1) d
  have v := paid_scaled c p g z (by norm_num : (0:ℝ) ≤ 1/2) d
  simp only [one_mul] at u
  simp only [div_mul_eq_mul_div,one_mul] at v
  unfold mix
  simp only [sum_add_distrib,← mul_sum]
  linarith only [no_cut c p g z,u,v,paid_scaled c p g z (by norm_num : (0:ℝ) ≤ 2) d]

theorem dyadic_gain (c : Closed C) (p : C ⊆ V.powerset) (g : Expands #V #(domain C) 3)
    {T : ℝ} (z : Debited V C T (1/3)) (d : ℕ) :
    309/100*#C - ((d+2-1:ℝ)*#C+#(domain C)/2^(d+2)) ≤ T := by
  have y (X : Finset α) (a : X ∈ C) : #(gens C X) ≤ 2^#V := by
    rw [← card_powerset]
    exact card_le_card fun _ w => mem_powerset.mpr
      ((mem_gens.mp w).1.trans (mem_powerset.mp (p a)))
  have u := (sum_le_sum (s:=C) fun X x => mixture (d:=d) (y X x) (gen_pos _ _)).trans
    (mixed_pay c p g z (d+2))
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← sum_div,
    ← Nat.cast_sum,volume,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at u
  push_cast at u
  linarith only [u]

end Frankl.QuarterMean
