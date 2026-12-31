module

public import Frankl.ThirtyOneHeads

/-!
# Bounds with the distinguished weight increased to the next average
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

lemma enlarge_peak (p : Peak V j g d e s) (v : e ≤ a) : Peak V j g d a s :=
  ⟨p.size,p.here,p.head,p.nonneg.trans v,p.pos,fun i hi => (p.rest i hi).trans v,p.full⟩

lemma change_step (p : Peak V j g d e s) (n : k < #V) (u : 0 < k)
    (z : Bounded V f k (k*a)) (v : e ≤ b) (w : k*b ≤ s-d+b) :
    Numbers d s (f j) a (dot V g f) b := by
  have r := enlarge_peak p v
  constructor
  rw [r.adjust_dot]
  exact add_le_add le_rfl (r.adjust_weight.many n u w z)

lemma first_estimates (p : Peak V j g d e s) (q : Regular V f h m)
    (l : 1*e ≤ s-d) (z : s-d ≤ 2*e) :
    ∃ a b, First h d e s m (f j) a b (dot V g f) ∧
      Numbers d s (f j) a (dot V g f) ((s-d)/1) := by
  obtain ⟨u,b,r⟩ := q.first p l z
  let a := min (1/2-h+m) ((h-m-1/4)/3)
  have b₁ : a ≤ 1/2-h+m := min_le_left ..
  have b₂ : a ≤ (h-m-1/4)/3 := min_le_right ..
  have c : u ≤ a := le_min (by linarith only [r.p_az]) (by linarith only [r.p_ar])
  have y : Bounded V f 2 ((2:ℕ)*a) := by norm_num; exact q.two
  have t := change_step p (by have := p.size; omega) (by decide) y
    (b:=(s-d)/1) (by linarith only [l]) (by norm_num; linarith)
  refine ⟨a,b,?_,t⟩
  · refine ⟨r.p_sa,r.p_sb,r.p_a.trans c,sub_nonneg.mpr b₁,?_,r.p_b,r.p_bz,r.p_br,?_, ?_⟩
    · linarith only [b₂]
    · linarith only [r.p_ab,c]
    linarith only [r.regular,mul_nonneg r.p_sb (sub_nonneg.mpr c)]

lemma next_estimates (p : Peak V j g d e s) (q : Regular V f h m)
    (l : 2*e ≤ s-d) (z : s-d ≤ 3*e) :
    ∃ a b, Next h d e s m (f j) a b (dot V g f) ∧
      Numbers d s (f j) a (dot V g f) ((s-d)/2) := by
  obtain ⟨u,b,r⟩ := q.next p l z
  let a := min (1/2-h+m) ((h-m-1/4)/7)
  have b₁ : a ≤ 1/2-h+m := min_le_left ..
  have b₂ : a ≤ (h-m-1/4)/7 := min_le_right ..
  have c : u ≤ a := le_min (by linarith only [r.p_az]) (by linarith only [r.p_ar])
  have y : Bounded V f 3 ((3:ℕ)*a) := by norm_num; exact q.three
  have t := change_step p (by have := p.size; omega) (by decide) y
    (b:=(s-d)/2) (by linarith only [l]) (by norm_num; linarith)
  refine ⟨a,b,?_,t⟩
  · refine ⟨r.p_sa,r.p_sb,r.p_a.trans c,sub_nonneg.mpr b₁,?_,r.p_b,r.p_bz,r.p_br,?_, ?_⟩
    · linarith only [b₂]
    · linarith only [r.p_ab,c]
    linarith only [r.regular,mul_nonneg r.p_sb (sub_nonneg.mpr c)]

lemma last_estimates (p : Peak V j g d e s) (q : Regular V f h m)
    (l : 3*e ≤ s-d) (v : 1/2 ≤ s) (w : e ≤ d) :
    ∃ a, Last h d e s m (f j) a (dot V g f) ∧
      Numbers d s (f j) a (dot V g f) ((s-d)/3) ∧
      (d ≤ 1/8 → Numbers d s (f j) a (dot V g f) d) := by
  obtain ⟨u,r⟩ := q.last p l
  let a := min (1/2-h+m) ((h-m-1/4)/15)
  have b₁ : a ≤ 1/2-h+m := min_le_left ..
  have b₂ : a ≤ (h-m-1/4)/15 := min_le_right ..
  have c : u ≤ a := le_min (by linarith only [r.p_az]) (by linarith only [r.p_ar])
  have y : Bounded V f 4 ((4:ℕ)*a) := by norm_num; exact q.four
  have t := change_step p (by have := p.size; omega) (by decide) y
    (b:=(s-d)/3) (by linarith only [l]) (by norm_num; linarith)
  refine ⟨a,?_,t,?_⟩
  · refine ⟨r.p_sa,r.p_a.trans c,sub_nonneg.mpr b₁,?_,?_⟩
    · linarith only [b₂]
    linarith only [r.regular,mul_nonneg (show 0 ≤ s-d+e by linarith only [p.nonneg,l]) (sub_nonneg.mpr c)]
  intro o
  exact change_step p (by have := p.size; omega) (by decide) y
    w (by norm_num; linarith only [v,o])


end Frankl.NearQuarter
