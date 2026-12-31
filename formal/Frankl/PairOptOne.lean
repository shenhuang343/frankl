module

public import Frankl.PairOptSplit

/-!
# Excluding a single fixed direction by the lower section
-/

@[expose] public section
namespace Frankl.PairOpt
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

lemma big_one (l : 39/128 ≤ x) (h : x ≤ 159/512) (g : s ≤ 2*x+2/125)
    (q : 0 ≤ s) (v : moment x s ≤ d*s) : 91/500 ≤ d := by
  by_contra! a
  have b := (moment_mono (u:=x) q g).trans v
  unfold moment at b
  linarith only [l,h,g,b,mul_le_mul_of_nonneg_right a.le q,
    mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]

lemma near_eighth (p : Admissible z r) (l : 15/128 ≤ z) (h : z ≤ 1/6) :
    3/8 ≤ r := by
  rcases le_total z (1/8) with a|a
  · linarith only [a,before_eighth p l a]
  linarith only [a,p.tiny h]

lemma one_conflict (l : 39/128 ≤ x) (h : x ≤ 159/512) (g : s ≤ 2*x+2/125)
    (b : 91/500 ≤ d) (a : d ≤ x-15/128)
    (t : s = d+(r+y)/2) (p : Admissible (x-d) r)
    (n : 0 ≤ y) (e : moment (x+d) y ≤ 2*d*y) : False := by
  have r₀ := near_eighth p (by linarith only [a]) (by linarith only [b,h])
  have z : (x+d)*(1-(x+d)) ≥ (243/500)*(1-243/500) := by
    linarith only [mul_nonneg (show 0 ≤ x+d-243/500 by linarith only [l,b])
      (show 0 ≤ 1-243/500-(x+d) by linarith only [h,a])]
  rcases le_total d (19/100) with m|m
  · have v : y ≤ 67/125 := by linarith only [t,r₀,b,h,g]
    have w := (moment_mono (u:=x+d) n v).trans e
    unfold moment at w
    linarith only [w,z,mul_le_mul_of_nonneg_right m n,v]
  have v : y ≤ 13/25 := by linarith only [t,r₀,m,h,g]
  have w := (moment_mono (u:=x+d) n v).trans e
  unfold moment at w
  linarith only [w,z,mul_le_mul_of_nonneg_right (show d ≤ 387/2000 by linarith only [a,h]) n,v]

theorem Witness.high_one (w : Witness V A f D) (p : Support V D U)
    (e : #(V \ U) = 1) (h : 39/256 ≤ lack V D) : False := by
  have a := p.size w.cut
  rw [e,pow_one] at a
  have l : 39/128 ≤ lack U (face₀ U D) := by linarith only [a,h]
  have u : lack U (face₀ U D) ≤ 159/512 := by linarith only [a,w.upper]
  have g : rim U (face₀ U D) ≤ 2*lack U (face₀ U D)+2/125 := by
    linarith only [a,w.high_one_bound p e h]
  have d := p.cut w.cut
  obtain ⟨i,v⟩ := dominant d (by linarith only [l]) (by linarith only [u])
  have b := big_one l u g (total_pos d) (moment_upper d v.bound)
  have z := w.max_rest p (w.min47 h) steep47 i v.mem
  rw [e,pow_one] at z
  obtain ⟨r,y,r₀,_,m,t,k⟩ := v.divide d
  exact one_conflict l u g b (by linarith only [a,z]) t r₀ m k


end Frankl.PairOpt
