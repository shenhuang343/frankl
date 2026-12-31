module

public import Frankl.ThirtyOneCounts

/-!
# Range of the cut density and the exact cap correction
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

noncomputable def correction (h m l : ℝ) := max 0 (2*h-15/16-(7*m+17*l)/12)

variable (p : Shortfall V j g q L B₀ μ h d e s T x m l)
include p

lemma Shortfall.price_ceiling :
    x ≤ 2*h+1/48-(7*m+17*l)/12-correction h m l := by
  unfold correction
  rcases max_choice (0:ℝ) (2*h-15/16-(7*m+17*l)/12) with a|a <;>
    rw [a] <;> linarith only [p.own,p.ceiling]

lemma Shortfall.basic : s/2 < x*(1-h) := by
  have v : s*(1/2) ≤ dot V g q := by
    rw [← p.full,sum_mul]
    exact sum_le_sum (fun i y => mul_le_mul_of_nonneg_left (p.floor _ y) (p.pos _ y))
  linarith only [v,p.failed]

lemma Shortfall.fixed : (s-d)/2 + d*q j < x*(1-h) := by
  have v : (s-d)*(1/2) ≤ dot (V.erase j) g q := by
    rw [← p.rest_weight.total,sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (p.floor _ (mem_of_mem_erase hi))
      (p.rest_weight.pos _ hi)
  have a := p.failed
  unfold dot at a v
  rw [← sum_erase_add _ _ p.here,p.head] at a
  linarith only [a,v]

lemma Shortfall.range_h : 31/128 ≤ h ∧ h ≤ 2/3 := by
  have a := (between p.base.profile).2
  refine ⟨by linarith only [p.left,p.ml,p.rich],?_⟩
  by_contra! u
  linarith only [p.basic,mul_le_mul_of_nonneg_right p.ceiling (sub_nonneg.mpr a),a,
    p.base.profile.reflect.small (by linarith only [u])]

lemma Shortfall.range_s : 1/2 ≤ s ∧ s ≤ 23*(1-h)/12 := by
  obtain ⟨a,b⟩ := p.range_h
  refine ⟨p.base.profile.plate (by linarith only [a]) (by linarith only [b]),?_⟩
  linarith only [p.basic,mul_le_mul_of_nonneg_right p.ceiling
    (sub_nonneg.mpr (between p.base.profile).2)]

lemma Shortfall.top_limit : μ j ≤ m := by
  have a := p.joint {j} (singleton_subset_iff.mpr p.here)
  simpa using a



omit p in
lemma fourfold (a : Admissible b y) (lo : 0 ≤ b) (hi : b ≤ 1/12) : 4*b ≤ y := by
  rcases lo.eq_or_lt with q|q
  · linarith only [q,a.tiny (by linarith only [hi])]
  have u := a.double q (by linarith only [hi])
  linarith only [u.tiny (by linarith only [hi])]

theorem Shortfall.large_unsaturated (r : 3/8 ≤ d) : q j ≠ 23/24 := by
  intro v
  have a := p.fixed
  rw [v] at a
  have b := p.base.drange.2.1
  have c := p.base.drange.2.2.1
  obtain ⟨u,y,f,g,t⟩ := p.base.sides
  have o : 0 ≤ 1-h := sub_nonneg.mpr (between p.base.profile).2
  rcases le_total (1-(h+d)) (1/12) with z|z
  · linarith only [a,t,mul_le_mul_of_nonneg_right p.ceiling o,b,c,
      f.unit (by linarith only [c,r]),fourfold g.reflect (by linarith only [c]) z]
  have n := g.reflect.double (by linarith only [z]) (by linarith only [r,b])
  have w := n.plate (by linarith only [z]) (by linarith only [b,r])
  have e : x ≤ 2*h+1/48 := by linarith only [p.own,p.ml,p.left]
  linarith only [a,t,b,f.tiny (by linarith only [r,z]),w,mul_le_mul_of_nonneg_right e o,
    sq_nonneg (1-2*h-23/96)]


end Frankl.NearQuarter
