module
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A one-sided five-node comparison

The derivative is continuous from the right at 0. Neither its value
nor its limit at 1 is needed. We apply Rolle inside the interval after
the first step.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalRolle
open Set

def Step (f f' : ℝ → ℝ) := ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' x) x

variable {f f₁ f₂ f₃ f₄ f₅ g g' : ℝ → ℝ} {x t : ℝ}

private lemma difference (h : Step f f₁) (u : Step g g') (d : ℝ) :
    Step (fun z => f z-d*g z) (fun z => f₁ z-d*g' z) :=
  fun z hz => (h z hz).fun_sub ((u z hz).const_mul d)

private lemma middle {a b : ℝ} (h : Step f f₁) (ha : 0 < a) (hab : a < b)
    (hb : b < 1) (l : f a = 0) (r : f b = 0) :
    ∃ c ∈ Ioo a b, f₁ c = 0 := by
  refine exists_hasDerivAt_eq_zero hab ?_ (l.trans r.symm) ?_
  · intro y hy
    exact (h y ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩).continuousAt.continuousWithinAt
  · exact fun y hy => h y ⟨ha.trans hy.1,hy.2.trans hb⟩

private lemma four (h₁ : Step f₁ f₂) (h₂ : Step f₂ f₃) (h₃ : Step f₃ f₄)
    (h₄ : Step f₄ f₅) (reg : ContinuousOn f₁ (Ico 0 1)) (left : f₁ 0=0)
    {a b c d : ℝ} (ha : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d) (hd : d < 1)
    (A : f₁ a=0) (B : f₁ b=0) (C : f₁ c=0) (D : f₁ d=0) :
    ∃ x ∈ Ioo (0:ℝ) 1, f₅ x = 0 := by
  have hb := ha.trans ab
  have hc := hb.trans bc
  have c1 := cd.trans hd
  have b1 := bc.trans c1
  have a1 := ab.trans b1
  obtain ⟨i,⟨i0,ia⟩,hi⟩ := exists_hasDerivAt_eq_zero (f' := f₂) ha
    (reg.mono (show Icc (0:ℝ) a ⊆ Ico 0 1 from fun _ h => ⟨h.1,h.2.trans_lt a1⟩))
    (left.trans A.symm) (fun _ h => h₁ _ ⟨h.1,h.2.trans a1⟩)
  obtain ⟨j,⟨aj,jb⟩,hj⟩ := middle h₁ ha ab b1 A B
  obtain ⟨k,⟨bk,kc⟩,hk⟩ := middle h₁ hb bc c1 B C
  obtain ⟨l,⟨cl,ld⟩,hl⟩ := middle h₁ hc cd hd C D
  obtain ⟨u,⟨iu,uj⟩,hu⟩ := middle h₂ i0 (ia.trans aj) (jb.trans b1) hi hj
  obtain ⟨v,⟨jv,vk⟩,hv⟩ := middle h₂ (ha.trans aj) (jb.trans bk) (kc.trans c1) hj hk
  obtain ⟨w,⟨kw,wl⟩,hw⟩ := middle h₂ (hb.trans bk) (kc.trans cl) (ld.trans hd) hk hl
  obtain ⟨m,⟨um,mv⟩,hm⟩ := middle h₃ (i0.trans iu) (uj.trans jv) (vk.trans (kc.trans c1)) hu hv
  have w1 := wl.trans (ld.trans hd)
  obtain ⟨n,⟨vn,nw⟩,hn⟩ := middle h₃ ((ha.trans aj).trans jv) (vk.trans kw) w1 hv hw
  have m0 := (i0.trans iu).trans um
  have n1 := nw.trans w1
  obtain ⟨z,⟨mz,zn⟩,hz⟩ := middle h₄ m0 (mv.trans vn) n1 hm hn
  exact ⟨z,⟨m0.trans mz,zn.trans n1⟩,hz⟩

private lemma five (h : Step f f₁) (h₁ : Step f₁ f₂) (h₂ : Step f₂ f₃)
    (h₃ : Step f₃ f₄) (h₄ : Step f₄ f₅) (c : ContinuousOn f (Icc 0 1))
    (c₁ : ContinuousOn f₁ (Ico 0 1)) (l : f 0=0) (r : f 1=0) (left : f₁ 0=0)
    (ht : t ∈ Ioo (0:ℝ) 1) (m : f t=0) (mid : f₁ t=0)
    (hx : x ∈ Ioo (0:ℝ) 1) (hxt : x ≠ t) (n : f x=0) :
    ∃ z ∈ Ioo (0:ℝ) 1, f₅ z = 0 := by
  have get {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1)
      (A : f a=0) (B : f b=0) : ∃ y ∈ Ioo a b, f₁ y=0 :=
    exists_hasDerivAt_eq_zero ab (c.mono (Icc_subset_Icc ha hb)) (A.trans B.symm)
      (fun _ v => h _ ⟨ha.trans_lt v.1,v.2.trans_le hb⟩)
  rcases lt_or_gt_of_ne hxt with u|u
  · obtain ⟨a,⟨pa,ax⟩,A⟩ := get le_rfl hx.1 hx.2.le l n
    obtain ⟨b,⟨xb,bt⟩,B⟩ := get hx.1.le u ht.2.le n m
    obtain ⟨d,⟨td,d1⟩,D⟩ := get ht.1.le ht.2 le_rfl m r
    exact four h₁ h₂ h₃ h₄ c₁ left pa (ax.trans xb) bt td d1 A B mid D
  · obtain ⟨a,⟨pa,at'⟩,A⟩ := get le_rfl ht.1 ht.2.le l m
    obtain ⟨b,⟨tb,bx⟩,B⟩ := get ht.1.le u hx.2.le m n
    obtain ⟨d,⟨xd,d1⟩,D⟩ := get hx.1.le hx.2 le_rfl n r
    exact four h₁ h₂ h₃ h₄ c₁ left pa at' tb (bx.trans xd) d1 A mid B D

private def q (t x : ℝ) := x^2*(x-t)^2*(x-1)
private def q₁ (t x : ℝ) := 3*t^2*x^2 - 2*t^2*x - 8*t*x^3 + 6*t*x^2 + 5*x^4 - 4*x^3
private def q₂ (t x : ℝ) := 6*t^2*x - 2*t^2 - 24*t*x^2 + 12*t*x + 20*x^3 - 12*x^2
private def q₃ (t x : ℝ) := 6*t^2 - 48*t*x + 12*t + 60*x^2 - 24*x
private def q₄ (t x : ℝ) := -48*t + 120*x - 24

private lemma steps (t : ℝ) : Step (q t) (q₁ t) ∧ Step (q₁ t) (q₂ t) ∧
    Step (q₂ t) (q₃ t) ∧ Step (q₃ t) (q₄ t) ∧ Step (q₄ t) (fun _ => 120) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro x _ <;> have X := hasDerivAt_id' x
  · convert (((X.pow 2).mul ((X.sub_const t).pow 2)).mul (X.sub_const 1)) using 1
    · rfl
    unfold q₁; simp only [Pi.pow_apply,Pi.mul_apply]; ring
  · convert ((((((X.pow 2).const_mul (3*t^2)).sub (X.const_mul (2*t^2))).sub
      ((X.pow 3).const_mul (8*t))).add ((X.pow 2).const_mul (6*t))).add
      ((X.pow 4).const_mul 5)).sub ((X.pow 3).const_mul 4) using 1
    · rfl
    unfold q₂; ring
  · convert (((((X.const_mul (6*t^2)).sub_const (2*t^2)).sub
      ((X.pow 2).const_mul (24*t))).add (X.const_mul (12*t))).add
      ((X.pow 3).const_mul 20)).sub ((X.pow 2).const_mul 12) using 1
    · rfl
    unfold q₃; ring
  · convert ((((X.const_mul (48*t)).const_sub (6*t^2)).add_const (12*t)).add
      ((X.pow 2).const_mul 60)).sub (X.const_mul 24) using 1
    · rfl
    unfold q₄; ring
  · convert ((X.const_mul 120).const_add (-48*t)).sub_const 24 using 1
    · rfl
    ring

theorem hermite (h : Step f f₁) (h₁ : Step f₁ f₂) (h₂ : Step f₂ f₃)
    (h₃ : Step f₃ f₄) (h₄ : Step f₄ f₅) (c : ContinuousOn f (Icc 0 1))
    (c₁ : ContinuousOn f₁ (Ico 0 1)) (l : f 0=0) (r : f 1=0) (left : f₁ 0=0)
    (ht : t ∈ Ioo (0:ℝ) 1) (m : f t=0) (mid : f₁ t=0)
    (neg : ∀ z ∈ Ioo (0:ℝ) 1, f₅ z < 0) (hx : x ∈ Ioo (0:ℝ) 1)
    (hxt : x ≠ t) : 0 < f x := by
  by_contra! bad
  have a : q t x < 0 := by
    unfold q
    exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hx.1)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hxt))) (sub_neg.mpr hx.2)
  let d := f x / q t x
  have hd : 0 ≤ d := div_nonneg_of_nonpos bad a.le
  obtain ⟨v,v₁,v₂,v₃,v₄⟩ := steps t
  obtain ⟨z,hz,E⟩ := five (difference h v d) (difference h₁ v₁ d) (difference h₂ v₂ d)
    (difference h₃ v₃ d) (difference h₄ v₄ d) (c.sub (by unfold q; fun_prop))
    (c₁.sub (by unfold q₁; fun_prop)) (by simp [l,q]) (by simp [r,q])
    (by simp [left,q₁]) ht (by simp [m,q]) (by rw [mid]; unfold q₁; ring)
    hx hxt (by rw [show d*q t x=f x from div_mul_cancel₀ _ a.ne, sub_self])
  linarith only [neg z hz,E,hd]

end Frankl.SignalRolle
