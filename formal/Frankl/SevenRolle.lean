module
public import Frankl.SignalRolle

/-!
# Interpolation at zero, one and two interior double nodes

A negative seventh derivative gives a lower supporting line after
dividing by x²(1-x)(x-t)². At zero only a continuous extension of the
first derivative is needed. There is no assumption on the derivative at one.
-/
@[expose] public section
noncomputable section
namespace Frankl.SevenRolle
open Set SignalRolle

private def zeros (f : ℝ → ℝ) (a : ℝ) : ℕ → Prop
  | 0 => True
  | n + 1 => ∃ b ∈ Ioo a 1, f b = 0 ∧ zeros f b n

variable {f g : ℝ → ℝ} {a b : ℝ} {n : ℕ}

private lemma extend (ab : a ≤ b) (h : zeros f b n) : zeros f a n := by
  cases n with
  | zero => trivial
  | succ k =>
    obtain ⟨x,⟨p,q⟩,v,r⟩ := h
    exact ⟨x,⟨ab.trans_lt p,q⟩,v,r⟩

private lemma descend (d : Step f g) (l : 0 ≤ a) (z : f a = 0)
    (h : zeros f a n) (c : ContinuousWithinAt f (Ici a) a) :
    zeros g a n := by
  induction n generalizing a with
  | zero => trivial
  | succ k ih =>
    obtain ⟨x,⟨p,q⟩,v,r⟩ := h
    have u := l.trans_lt p
    have reg : ContinuousOn f (Icc a x) := by
      intro y hy
      rcases hy.1.eq_or_lt with e|e
      · subst y
        exact c.mono Icc_subset_Ici_self
      exact (d y ⟨l.trans_lt e,hy.2.trans_lt q⟩).continuousAt.continuousWithinAt
    obtain ⟨y,⟨ay,yx⟩,w⟩ := exists_hasDerivAt_eq_zero (f' := g) p reg (z.trans v.symm)
      (fun _ m => d _ ⟨l.trans_lt m.1,m.2.trans q⟩)
    have more := ih u.le v r (d x ⟨u,q⟩).continuousAt.continuousWithinAt
    exact ⟨y,⟨ay,yx.trans q⟩,w,extend yx.le more⟩

private lemma inside (d : Step f g) (h : zeros f 0 (n+1)) : zeros g 0 n := by
  obtain ⟨x,hx,z,r⟩ := h
  exact extend hx.1.le (descend d hx.1.le z r (d x hx).continuousAt.continuousWithinAt)

private lemma cuts (d : Step f g) (c : ContinuousOn f (Icc 0 1))
    (l : f 0=0) (r : f 1=0) {t u x : ℝ}
    (ht : 0 < t) (tu : t < u) (hu : u < 1) (z : f t=0) (w : f u=0)
    (p : g t=0) (q : g u=0) (hx : x ∈ Ioo (0:ℝ) 1) (v : f x=0)
    (xt : x ≠ t) (xu : x ≠ u) : zeros g 0 6 := by
  have get {i j : ℝ} (hi : 0 ≤ i) (ij : i < j) (hj : j ≤ 1)
      (a : f i=0) (b : f j=0) : ∃ k ∈ Ioo i j, g k=0 :=
    exists_hasDerivAt_eq_zero ij (c.mono (Icc_subset_Icc hi hj)) (a.trans b.symm)
      (fun _ e => d _ ⟨hi.trans_lt e.1,e.2.trans_le hj⟩)
  have t1 := tu.trans hu
  have u0 := ht.trans tu
  rcases lt_or_gt_of_ne xt with h|h
  · obtain ⟨i,⟨i0,ix⟩,a⟩ := get le_rfl hx.1 hx.2.le l v
    obtain ⟨j,⟨xj,jt⟩,b⟩ := get hx.1.le h t1.le v z
    obtain ⟨k,⟨tk,ku⟩,e⟩ := get ht.le tu hu.le z w
    obtain ⟨s,⟨us,s1⟩,f⟩ := get u0.le hu le_rfl w r
    exact ⟨i,⟨i0,ix.trans hx.2⟩,a,j,⟨ix.trans xj,jt.trans t1⟩,b,t,⟨jt,t1⟩,p,
      k,⟨tk,ku.trans hu⟩,e,u,⟨ku,hu⟩,q,s,⟨us,s1⟩,f,True.intro⟩
  obtain ⟨i,⟨i0,it⟩,a⟩ := get le_rfl ht t1.le l z
  refine ⟨i,⟨i0,it.trans t1⟩,a,t,⟨it,t1⟩,p,?_⟩
  rcases lt_or_gt_of_ne xu with g|g
  · obtain ⟨j,⟨tj,jx⟩,b⟩ := get ht.le h hx.2.le z v
    obtain ⟨k,⟨xk,ku⟩,e⟩ := get hx.1.le g hu.le v w
    obtain ⟨s,⟨us,s1⟩,f⟩ := get u0.le hu le_rfl w r
    exact ⟨j,⟨tj,jx.trans hx.2⟩,b,k,⟨jx.trans xk,ku.trans hu⟩,e,
      u,⟨ku,hu⟩,q,s,⟨us,s1⟩,f,True.intro⟩
  obtain ⟨j,⟨tj,ju⟩,b⟩ := get ht.le tu hu.le z w
  obtain ⟨k,⟨uk,kx⟩,e⟩ := get u0.le g hx.2.le w v
  obtain ⟨s,⟨xs,s1⟩,f⟩ := get hx.1.le hx.2 le_rfl v r
  exact ⟨j,⟨tj,ju.trans hu⟩,b,u,⟨ju,hu⟩,q,k,⟨uk,kx.trans hx.2⟩,e,
    s,⟨kx.trans xs,s1⟩,f,True.intro⟩


structure Jet where
  f : ℝ → ℝ
  g : ℝ → ℝ
  v₂ : ℝ → ℝ
  v₃ : ℝ → ℝ
  v₄ : ℝ → ℝ
  v₅ : ℝ → ℝ
  v₆ : ℝ → ℝ
  v₇ : ℝ → ℝ
  d : Step f g
  d₁ : Step g v₂
  d₂ : Step v₂ v₃
  d₃ : Step v₃ v₄
  d₄ : Step v₄ v₅
  d₅ : Step v₅ v₆
  d₆ : Step v₆ v₇
  cont : ContinuousOn f (Icc 0 1)
  extend_zero : ContinuousWithinAt g (Ici 0) 0

private lemma minus {u v y z : ℝ → ℝ} (h : Step u v) (k : Step y z) :
    Step (fun x => u x-y x) (fun x => v x-z x) :=
  fun x hx => (h x hx).fun_sub (k x hx)

private def Jet.minus (A B : Jet) : Jet :=
  ⟨fun x => A.f x-B.f x,fun x => A.g x-B.g x,fun x => A.v₂ x-B.v₂ x,
   fun x => A.v₃ x-B.v₃ x,fun x => A.v₄ x-B.v₄ x,fun x => A.v₅ x-B.v₅ x,
   fun x => A.v₆ x-B.v₆ x,fun x => A.v₇ x-B.v₇ x,
   SevenRolle.minus A.d B.d,SevenRolle.minus A.d₁ B.d₁,SevenRolle.minus A.d₂ B.d₂,
   SevenRolle.minus A.d₃ B.d₃,SevenRolle.minus A.d₄ B.d₄,SevenRolle.minus A.d₅ B.d₅,
   SevenRolle.minus A.d₆ B.d₆,A.cont.sub B.cont,A.extend_zero.sub B.extend_zero⟩

theorem seventh_zero (A : Jet) {t u x : ℝ}
    (l : A.f 0=0) (r : A.f 1=0) (l' : A.g 0=0) (ht : 0 < t) (tu : t < u)
    (hu : u < 1) (z : A.f t=0) (w : A.f u=0) (p : A.g t=0) (q : A.g u=0)
    (hx : x ∈ Ioo (0:ℝ) 1) (v : A.f x=0) (xt : x ≠ t) (xu : x ≠ u) :
    ∃ y ∈ Ioo (0:ℝ) 1, A.v₇ y=0 := by
  have v₁ := cuts A.d A.cont l r ht tu hu z w p q hx v xt xu
  have v₂ := descend A.d₁ le_rfl l' v₁ A.extend_zero
  have v₃ := inside A.d₂ v₂
  have v₄ := inside A.d₃ v₃
  have v₅ := inside A.d₄ v₄
  have v₆ := inside A.d₅ v₅
  obtain ⟨y,hy,k,_⟩ := inside A.d₆ v₆
  exact ⟨y,hy,k⟩


private def pol (a b c d e z x : ℝ) :=
  a*x^2 + b*x^3 + c*x^4 + d*x^5 + e*x^6 + z*x^7

private def pol₁ (a b c d e z x : ℝ) :=
  2*a*x + 3*b*x^2 + 4*c*x^3 + 5*d*x^4 + 6*e*x^5 + 7*z*x^6

private def pol₂ (a b c d e z x : ℝ) :=
  2*a + 6*b*x + 12*c*x^2 + 20*d*x^3 + 30*e*x^4 + 42*z*x^5

private def pol₃ (_a b c d e z x : ℝ) :=
  6*b + 24*c*x + 60*d*x^2 + 120*e*x^3 + 210*z*x^4

private def pol₄ (_a _b c d e z x : ℝ) :=
  24*c + 120*d*x + 360*e*x^2 + 840*z*x^3

private def pol₅ (_a _b _c d e z x : ℝ) :=
  120*d + 720*e*x + 2520*z*x^2

private def pol₆ (_a _b _c _d e z x : ℝ) :=
  720*e + 5040*z*x

private def pol₇ (_a _b _c _d _e z _x : ℝ) :=
  5040*z

private def powers (a b c d e z : ℝ) : Jet := by
  refine ⟨pol a b c d e z,
    pol₁ a b c d e z,
    pol₂ a b c d e z,
    pol₃ a b c d e z,
    pol₄ a b c d e z,
    pol₅ a b c d e z,
    pol₆ a b c d e z,
    pol₇ a b c d e z,
    ?_,?_,?_,?_,?_,?_,?_,by unfold pol; fun_prop,by unfold pol₁; fun_prop⟩
  all_goals
    intro x _
    have X := hasDerivAt_id' x
    have _C (y : ℝ) := hasDerivAt_const (x := x) (c := y)
  · convert (((((((X.fun_pow 2).const_mul (a)).fun_add ((X.fun_pow 3).const_mul (b))).fun_add ((X.fun_pow 4).const_mul (c))).fun_add ((X.fun_pow 5).const_mul (d))).fun_add ((X.fun_pow 6).const_mul (e))).fun_add ((X.fun_pow 7).const_mul (z))) using 1
    · rfl
    unfold pol₁
    ring
  · convert ((((((X.const_mul (2*a)).fun_add ((X.fun_pow 2).const_mul (3*b))).fun_add ((X.fun_pow 3).const_mul (4*c))).fun_add ((X.fun_pow 4).const_mul (5*d))).fun_add ((X.fun_pow 5).const_mul (6*e))).fun_add ((X.fun_pow 6).const_mul (7*z))) using 1
    · rfl
    unfold pol₂
    ring
  · convert ((((((_C (2*a)).fun_add (X.const_mul (6*b))).fun_add ((X.fun_pow 2).const_mul (12*c))).fun_add ((X.fun_pow 3).const_mul (20*d))).fun_add ((X.fun_pow 4).const_mul (30*e))).fun_add ((X.fun_pow 5).const_mul (42*z))) using 1
    · rfl
    unfold pol₃
    ring
  · convert (((((_C (6*b)).fun_add (X.const_mul (24*c))).fun_add ((X.fun_pow 2).const_mul (60*d))).fun_add ((X.fun_pow 3).const_mul (120*e))).fun_add ((X.fun_pow 4).const_mul (210*z))) using 1
    · rfl
    unfold pol₄
    ring
  · convert ((((_C (24*c)).fun_add (X.const_mul (120*d))).fun_add ((X.fun_pow 2).const_mul (360*e))).fun_add ((X.fun_pow 3).const_mul (840*z))) using 1
    · rfl
    unfold pol₅
    ring
  · convert (((_C (120*d)).fun_add (X.const_mul (720*e))).fun_add ((X.fun_pow 2).const_mul (2520*z))) using 1
    · rfl
    unfold pol₆
    ring
  · convert ((_C (720*e)).fun_add (X.const_mul (5040*z))) using 1
    · rfl
    unfold pol₇
    ring


def mass (u x : ℝ) := x^2*(x-u)^2*(1-x)

def mass₁ (u x : ℝ) :=
  2*x*(x-u)^2*(1-x) + 2*x^2*(x-u)*(1-x) - x^2*(x-u)^2

private def support (u t A B D : ℝ) : Jet :=
  let k := A-D*t^2
  let l := B+2*D*t
  let s := -(2*u+u^2)
  let h := 1+2*u
  powers (u^2*k) (s*k+u^2*l) (h*k+s*l-u^2*D)
    (-k+h*l-s*D) (-l-h*D) D

private lemma support_val (u t A B D x : ℝ) :
    (support u t A B D).f x = mass u x * (A+B*x-D*(x-t)^2) := by
  simp only [support,powers,pol,mass]
  ring

private lemma support_slope (u t A B D x : ℝ) :
    (support u t A B D).g x =
      mass₁ u x*(A+B*x-D*(x-t)^2) + mass u x*(B-2*D*(x-t)) := by
  simp only [support,powers,pol₁,mass,mass₁]
  ring

private lemma support_last (u t A B D x : ℝ) :
    (support u t A B D).v₇ x = 5040*D := rfl

theorem tangent (F : Jet) {t u : ℝ}
    (l : F.f 0=0) (r : F.f 1=0) (l' : F.g 0=0) (ht : 0 < t)
    (tu : t < u) (hu : u < 1) (w : F.f u=0) (q : F.g u=0)
    (neg : ∀ y ∈ Ioo (0:ℝ) 1, F.v₇ y < 0) {A B : ℝ}
    (z : F.f t=mass u t*(A+B*t))
    (p : F.g t=mass₁ u t*(A+B*t) + mass u t*B)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (xt : x ≠ t) (xu : x ≠ u) :
    mass u x*(A+B*x) < F.f x := by
  by_contra! bad
  have mx : 0 < mass u x := mul_pos (mul_pos (sq_pos_of_pos hx.1)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr xu))) (sub_pos.mpr hx.2)
  let D := (mass u x*(A+B*x)-F.f x)/(mass u x*(x-t)^2)
  have k := mul_pos mx (sq_pos_of_ne_zero (sub_ne_zero.mpr xt))
  have d : 0 ≤ D := div_nonneg (sub_nonneg.mpr bad) k.le
  have E : D*(mass u x*(x-t)^2)=mass u x*(A+B*x)-F.f x := div_mul_cancel₀ _ k.ne'
  let H := F.minus (support u t A B D)
  have value (y : ℝ) : H.f y = F.f y - mass u y*(A+B*y-D*(y-t)^2) := by
    change F.f y - (support u t A B D).f y = _
    rw [support_val]
  have slope (y : ℝ) : H.g y = F.g y -
      (mass₁ u y*(A+B*y-D*(y-t)^2) + mass u y*(B-2*D*(y-t))) := by
    change F.g y - (support u t A B D).g y = _
    rw [support_slope]
  obtain ⟨y,hy,j⟩ := seventh_zero H (by simp [value,l,mass]) (by simp [value,r,mass])
    (by simp [slope,l',mass,mass₁]) ht tu hu (by simp [value,z]) (by simp [value,w,mass])
    (by simp [slope,p]) (by simp [slope,q,mass,mass₁]) hx
    (by rw [value]; linarith only [E]) xt xu
  change F.v₇ y - (support u t A B D).v₇ y = 0 at j
  rw [support_last] at j
  linarith only [j,neg y hy,d]

theorem support_line (F : Jet) {t u : ℝ}
    (l : F.f 0=0) (r : F.f 1=0) (l' : F.g 0=0) (ht : 0 < t)
    (tu : t < u) (hu : u < 1) (w : F.f u=0) (q : F.g u=0)
    (neg : ∀ y ∈ Ioo (0:ℝ) 1, F.v₇ y < 0) {A B : ℝ}
    (z : F.f t=mass u t*(A+B*t))
    (p : F.g t=mass₁ u t*(A+B*t)+mass u t*B)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    mass u x*(A+B*x) ≤ F.f x := by
  rcases hx.1.eq_or_lt with h|h
  · simp [← h,l,mass]
  rcases hx.2.eq_or_lt with e|e
  · simp [e,r,mass]
  by_cases a : x = t
  · rw [a,z]
  by_cases b : x = u
  · simp [b,w,mass]
  exact (tangent F l r l' ht tu hu w q neg z p ⟨h,e⟩ a b).le

end Frankl.SevenRolle
