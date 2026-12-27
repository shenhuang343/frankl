module

public import Frankl.TriangleWedge

/-!
# Passing from a sorted comparison to tests at a common value

The observed value can vary from triangle to triangle. The later
averaging argument needs a single upper bound for all of them.
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle.Price
open Real

variable (P : Price)

def charge (x d e f : ℝ) := P.edge x d e f + P.wedge x d f e
def total (x d e f : ℝ) :=
  P.charge x d e f + P.charge x e f d + P.charge x f d e

def near (x d e f : ℝ) :=
  P.split (P.beta f) x d e f + P.split (P.beta f) x e f d + P.split 0 x f d e

def far (x d e f : ℝ) :=
  P.split 0 x d e f + P.split 0 x e f d + P.split 0 x f d e -
    (P.debit x d e f + P.debit x e f d + P.debit x f d e)

def check (x d e f : ℝ) :=
  if f ≤ P.V then P.near x d e f else P.far x d e f

variable {d e f x y : ℝ}

lemma rotate (x d e f : ℝ) : P.total x d e f = P.total x e f d := by
  unfold total
  ring

lemma reverse (x d e f : ℝ) : P.total x d e f = P.total x d f e := by
  unfold total charge
  rw [P.wedge_symm x d f e,P.wedge_symm x e d f,P.wedge_symm x f e d]
  unfold edge
  ring

lemma near_bound (h1 : d < 2*P.m) (h2 : e < 2*P.m) (h3 : f < 2*P.m)
    (hv : f ≤ P.V) (x : ℝ) : P.total x d e f ≤ P.near x d e f := by
  unfold total charge near
  rw [P.wedge_zero x d f e hv,P.wedge_symm x f e d,P.wedge_zero x e f d hv,
    ← P.expand _ _ _ _ _ h1,← P.expand _ _ _ _ _ h2,← P.expand _ _ _ _ _ h3]
  linarith only [P.near_wedge x e d f hv]

lemma far_eq (h1 : d < 2*P.m) (h2 : e < 2*P.m) (h3 : f < 2*P.m)
    (hd : P.V < d) (he : P.V < e) (hf : P.V < f) (x : ℝ) :
    P.total x d e f = P.far x d e f := by
  unfold total charge far
  rw [P.wedge_symm x d f e,P.wedge_symm x e d f,P.wedge_symm x f e d,
    P.wedge_full _ _ _ _ hf hd,P.wedge_full _ _ _ _ hd he,P.wedge_full _ _ _ _ he hf,
    ← P.expand _ _ _ _ _ h1,← P.expand _ _ _ _ _ h2,← P.expand _ _ _ _ _ h3]
  ring

lemma bound_sorted (hf : 0 ≤ f) (he : f ≤ e) (hd : e ≤ d)
    (h1 : d < 2*P.m) (ht : d ≤ e+f)
    (hx : 0 ≤ x) (hy : x ≤ y) : P.total y d e f ≤ P.check x d e f := by
  have he0 := hf.trans he
  have hd0 := he0.trans hd
  have h2 := hd.trans_lt h1
  have h3 := he.trans_lt h2
  have hs : e ≤ f+d := by linarith only [hd,hf]
  have hr : f ≤ d+e := by linarith only [he,hd0]
  unfold check
  split
  next hv =>
    have hb := (P.beta_bounds hf hv).2
    apply (P.near_bound h1 h2 h3 hv y).trans
    exact add_le_add (add_le_add
      (P.split_anti hd0 h1 ht hb hx hy) (P.split_anti he0 h2 hs hb hx hy))
      (P.split_anti hf h3 hr zero_le_one hx hy)
  next hv =>
    have hvf := lt_of_not_ge hv
    have hve := hvf.trans_le he
    have hvd := hve.trans_le hd
    rw [P.far_eq h1 h2 h3 hvd hve hvf]
    exact sub_le_sub (add_le_add (add_le_add
      (P.split_anti hd0 h1 ht zero_le_one hx hy) (P.split_anti he0 h2 hs zero_le_one hx hy))
      (P.split_anti hf h3 hr zero_le_one hx hy)) (add_le_add (add_le_add
        (P.debit_mono hvd hve hvf hx hy) (P.debit_mono hve hvf hvd hx hy))
        (P.debit_mono hvf hvd hve hx hy))

lemma below (hy : 0 ≤ y) (hf : 0 ≤ f) (he : f ≤ e) (hd : e ≤ d)
    (h1 : d < 2*P.m) (ht : d ≤ e+f) (hc : d ≤ P.C) : P.total y d e f ≤ 0 := by
  apply (P.bound_sorted hf he hd h1 ht le_rfl hy).trans
  have hh (z : ℝ) (hz : z ≤ P.C) : P.g z = 0 := by
    simp only [g,max_eq_right (sub_nonpos.mpr hz),mul_zero]
  have a := hh d hc
  have b := hh e (hd.trans hc)
  have c := hh f (he.trans (hd.trans hc))
  simp only [check,near,far,split,debit,h,U,R,a,b,c,pow_two,zero_mul,mul_zero,zero_add,add_zero,
    sub_zero,neg_zero,min_self,max_self,sqrt_zero,ite_self,le_refl]

end Frankl.Triangle.Price
