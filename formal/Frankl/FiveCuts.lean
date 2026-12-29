module

public import Frankl.WindowValues

/-!
# Five truncation heights for a class with large volume
-/

@[expose] public section
namespace Frankl.SignedGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows QuarterMean StopProfile

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

noncomputable def paid₅ (t o : ℝ) := 3*min 1 t - (1-3/8*tau t)*o

noncomputable def mix₅ (t o : ℝ) :=
  6*paid₅ (8*t) o+16*paid₅ (4*t) o+22*paid₅ (2*t) o+28*paid₅ t o+28*paid₅ (t/2) o

variable {u o t k : ℝ}

lemma paid₅_small (h : u ≤ 1) : paid₅ u o = 3*u-5/8*o := by
  unfold paid₅ tau
  rw [min_eq_right h,min_eq_left (by linarith [le_max_left (2-u) (0:ℝ)] : (1:ℝ) ≤ max (2-u) 0)]
  ring

lemma paid₅_medium (a : 1 ≤ u) (b : u ≤ 2) :
    paid₅ u o = 3-(1-3/8*(2-u))*o := by
  unfold paid₅ tau
  rw [min_eq_left a,max_eq_left (by linarith : (0:ℝ) ≤ 2-u),
    min_eq_right (by linarith : 2-u ≤ (1:ℝ))]
  ring

lemma paid₅_full (a : 2 ≤ u) : paid₅ u o = 3-o := by
  unfold paid₅ tau
  rw [min_eq_left (by linarith : 1 ≤ u),max_eq_right (by linarith : 2-u ≤ 0),
    min_eq_right zero_le_one]
  ring

lemma height0 (b : t ≤ 1/16) (h : 5 ≤ k) (s : o ≤ k-6+32*t) :
    360-100*(k-1+t) ≤ mix₅ t o := by
  unfold mix₅
  rw [paid₅_small (by linarith : 8*t ≤ 1),
    paid₅_small (by linarith : 4*t ≤ 1),
    paid₅_small (by linarith : 2*t ≤ 1),
    paid₅_small (by linarith : t ≤ 1),
    paid₅_small (by linarith : t/2 ≤ 1)]
  linarith only [b,s,h]

lemma height1 (b : t ≤ 1/8) (h : 5 ≤ k) (s : o ≤ k-5+16*t) :
    360-100*(k-1+t) ≤ mix₅ t o := by
  unfold mix₅
  rw [paid₅_small (by linarith : 8*t ≤ 1),
    paid₅_small (by linarith : 4*t ≤ 1),
    paid₅_small (by linarith : 2*t ≤ 1),
    paid₅_small (by linarith : t ≤ 1),
    paid₅_small (by linarith : t/2 ≤ 1)]
  linarith only [b,s,h]

lemma height2 (a : 1/8 ≤ t) (b : t ≤ 1/4) (h : 5 ≤ k) (s : o ≤ k-4+8*t) :
    360-100*(k-1+t) ≤ mix₅ t o := by
  unfold mix₅
  rw [paid₅_medium (by linarith : 1 ≤ 8*t) (by linarith),
    paid₅_small (by linarith : 4*t ≤ 1),
    paid₅_small (by linarith : 2*t ≤ 1),
    paid₅_small (by linarith : t ≤ 1),
    paid₅_small (by linarith : t/2 ≤ 1)]
  have p := mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ 100-3/8*(6*(2-8*t)+94) by linarith only [a])
  have q := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)
  have r := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  linarith only [p,q,r,h,a,b]

lemma height3 (a : 1/4 ≤ t) (b : t ≤ 1/2) (h : 5 ≤ k) (s : o ≤ k-3+4*t) :
    360-100*(k-1+t) ≤ mix₅ t o := by
  unfold mix₅
  rw [paid₅_full (by linarith : 2 ≤ 8*t),
    paid₅_medium (by linarith : 1 ≤ 4*t) (by linarith),
    paid₅_small (by linarith : 2*t ≤ 1),
    paid₅_small (by linarith : t ≤ 1),
    paid₅_small (by linarith : t/2 ≤ 1)]
  have p := mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ 100-3/8*(16*(2-4*t)+78) by linarith only [a])
  have q := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)
  have r := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  linarith only [p,q,r,h,a,b]

lemma height4 (a : 1/2 ≤ t) (b : t ≤ 1) (h : 5 ≤ k) (s : o ≤ k-2+2*t) :
    360-100*(k-1+t) ≤ mix₅ t o := by
  unfold mix₅
  rw [paid₅_full (by linarith : 2 ≤ 8*t),
    paid₅_full (by linarith : 2 ≤ 4*t),
    paid₅_medium (by linarith : 1 ≤ 2*t) (by linarith),
    paid₅_small (by linarith : t ≤ 1),
    paid₅_small (by linarith : t/2 ≤ 1)]
  have p := mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ 100-3/8*(22*(2-2*t)+56) by linarith only [a])
  have q := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)
  have r := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  linarith only [p,q,r,h,a,b]

lemma height5 (a : 1 ≤ t) (b : t ≤ 2) (h : 5 ≤ k) (s : o ≤ k-1+t) :
    360-100*(k-1+t) ≤ mix₅ t o := by
  unfold mix₅
  rw [paid₅_full (by linarith : 2 ≤ 8*t),
    paid₅_full (by linarith : 2 ≤ 4*t),
    paid₅_full (by linarith : 2 ≤ 2*t),
    paid₅_medium (by linarith : 1 ≤ t) (by linarith),
    paid₅_small (by linarith : t/2 ≤ 1)]
  have p := mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ 100-3/8*(28*(2-t)+28) by linarith only [a])
  have q := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)
  have r := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  linarith only [p,q,r,h,a,b]

lemma height6 (a : 2 ≤ t) (b : t ≤ 4) (h : 5 ≤ k) (s : o ≤ k+t/2) :
    360-100*(k-1+t) ≤ mix₅ t o := by
  unfold mix₅
  rw [paid₅_full (by linarith : 2 ≤ 8*t),
    paid₅_full (by linarith : 2 ≤ 4*t),
    paid₅_full (by linarith : 2 ≤ 2*t),
    paid₅_full (by linarith : 2 ≤ t),
    paid₅_medium (by linarith : 1 ≤ t/2) (by linarith)]
  have p := mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ 100-3/8*(28*(2-t/2)) by linarith only [a])
  have q := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)
  have r := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  linarith only [p,q,r,h,a,b]

lemma height7 (a : 4 ≤ t) (s : o ≤ k+t/2) :
    360-100*(k-1+t) ≤ mix₅ t o := by
  unfold mix₅
  rw [paid₅_full (by linarith : 2 ≤ 8*t),
    paid₅_full (by linarith : 2 ≤ 4*t),
    paid₅_full (by linarith : 2 ≤ 2*t),
    paid₅_full (by linarith : 2 ≤ t),
    paid₅_full (by linarith : 2 ≤ t/2)]
  linarith only [s,a]


lemma mixture₅ {n j d : ℕ} (s : j ≤ 2^n) (p : 0 < j) :
    360-100*(((d+5:ℕ):ℝ)-1+(j:ℝ)/2^(d+5)) ≤ mix₅ ((j:ℝ)/2^(d+5)) (omissions j) := by
  have h : 5 ≤ ((d+5:ℕ):ℝ) := by exact_mod_cast (by omega : 5 ≤ d+5)
  rcases le_total ((j:ℝ)/2^(d+5)) (1/16) with b0|a1
  · apply height0 b0 h
    have v := MinimumShadow.line n j (d+0) s p
    rw [show (j:ℝ)/2^(d+0) = 32*(j/2^(d+5)) by
      rw [pow_add,pow_add];field_simp;ring] at v
    push_cast at v ⊢
    linarith only [v]
  rcases le_total ((j:ℝ)/2^(d+5)) (1/8) with b1|a2
  · apply height1 b1 h
    have v := MinimumShadow.line n j (d+1) s p
    rw [show (j:ℝ)/2^(d+1) = 16*(j/2^(d+5)) by
      rw [pow_add,pow_add];field_simp;ring] at v
    push_cast at v ⊢
    linarith only [v]
  rcases le_total ((j:ℝ)/2^(d+5)) (1/4) with b2|a3
  · apply height2 a2 b2 h
    have v := MinimumShadow.line n j (d+2) s p
    rw [show (j:ℝ)/2^(d+2) = 8*(j/2^(d+5)) by
      rw [pow_add,pow_add];field_simp;ring] at v
    push_cast at v ⊢
    linarith only [v]
  rcases le_total ((j:ℝ)/2^(d+5)) (1/2) with b3|a4
  · apply height3 a3 b3 h
    have v := MinimumShadow.line n j (d+3) s p
    rw [show (j:ℝ)/2^(d+3) = 4*(j/2^(d+5)) by
      rw [pow_add,pow_add];field_simp;ring] at v
    push_cast at v ⊢
    linarith only [v]
  rcases le_total ((j:ℝ)/2^(d+5)) (1) with b4|a5
  · apply height4 a4 b4 h
    have v := MinimumShadow.line n j (d+4) s p
    rw [show (j:ℝ)/2^(d+4) = 2*(j/2^(d+5)) by
      rw [pow_add,pow_add];field_simp] at v
    push_cast at v ⊢
    linarith only [v]
  rcases le_total ((j:ℝ)/2^(d+5)) (2) with b5|a6
  · apply height5 a5 b5 h
    exact MinimumShadow.line n j (d+5) s p
  rcases le_total ((j:ℝ)/2^(d+5)) (4) with b6|a7
  · apply height6 a6 b6 h
    have v := MinimumShadow.line n j (d+6) s p
    rw [show (j:ℝ)/2^(d+6) = (j/2^(d+5))/2 by
      rw [pow_add,pow_add];field_simp] at v
    push_cast at v ⊢
    linarith only [v]
  apply height7 a7
  have v := MinimumShadow.line n j (d+6) s p
  rw [show (j:ℝ)/2^(d+6) = (j/2^(d+5))/2 by
    rw [pow_add,pow_add];field_simp] at v
  push_cast at v ⊢
  linarith only [v]

lemma pay_height₅ (c : Closed C) (p : C ⊆ V.powerset) (g : Expands #V #(domain C) 3)
    {T : ℝ} (z : Debited V C T (3/8)) (h : 0 ≤ t) :
    ∑ X ∈ C, paid₅ (t*#(gens C X)) (omissions #(gens C X)) ≤ T := by
  have b := LevelGap.single c p g h
  have a := z t h
  unfold height at b
  unfold paid₅
  rw [sum_sub_distrib,← mul_sum]
  unfold unpaid at a
  linarith only [a,b]

lemma paid₅_scaled (c : Closed C) (p : C ⊆ V.powerset) (g : Expands #V #(domain C) 3)
    {T : ℝ} (z : Debited V C T (3/8)) (h : 0 ≤ t) (d : ℕ) :
    ∑ X ∈ C, paid₅ (t*(#(gens C X)/2^d)) (omissions #(gens C X)) ≤ T := by
  have k := pay_height₅ c p g z (by positivity : 0 ≤ t/2^d)
  simp only [div_mul_eq_mul_div,← mul_div_assoc] at k ⊢
  exact k

lemma together (c : Closed C) (p : C ⊆ V.powerset) (g : Expands #V #(domain C) 3)
    {T : ℝ} (z : Debited V C T (3/8)) (d : ℕ) :
    ∑ X ∈ C, mix₅ (#(gens C X)/2^d) (omissions #(gens C X)) ≤ 100*T := by
  have u := paid₅_scaled c p g z (by norm_num : (0:ℝ) ≤ 1) d
  have v := paid₅_scaled c p g z (by norm_num : (0:ℝ) ≤ 1/2) d
  simp only [one_mul] at u
  simp only [div_mul_eq_mul_div,one_mul] at v
  unfold mix₅
  simp only [sum_add_distrib,← mul_sum]
  linarith only [paid₅_scaled c p g z (by norm_num : (0:ℝ) ≤ 8) d,
    paid₅_scaled c p g z (by norm_num : (0:ℝ) ≤ 4) d,u,v,
    paid₅_scaled c p g z (by norm_num : (0:ℝ) ≤ 2) d]

theorem five_gain (c : Closed C) (p : C ⊆ V.powerset) (g : Expands #V #(domain C) 3)
    {T : ℝ} (z : Debited V C T (3/8)) (d : ℕ) :
    18/5*#C - ((d+5-1:ℝ)*#C+#(domain C)/2^(d+5)) ≤ T := by
  have y (X : Finset α) (a : X ∈ C) : #(gens C X) ≤ 2^#V := by
    rw [← card_powerset]
    exact card_le_card fun _ w => mem_powerset.mpr
      ((mem_gens.mp w).1.trans (mem_powerset.mp (p a)))
  have u := (sum_le_sum (s:=C) fun X x => mixture₅ (d:=d) (y X x) (gen_pos _ _)).trans
    (together c p g z (d+5))
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← sum_div,
    ← Nat.cast_sum,volume,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at u
  push_cast at u
  linarith only [u]

end Frankl.SignedGap
