module

public import Frankl.TriangleMean

/-!
# The Gram kernel of equifrequent binary columns

The kernel has entries V minus half-disagreement. A constant coordinate
absorbs the slack between V and the binary variance. This permits the
conditional bound and the correction to use the same representation.
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle
open SignalMean Real

variable {I J : Type*} [Fintype I] [Fintype J]

structure Frame (J : Type*) [Fintype J] (d : I → I → ℝ) (V : ℝ) where
  b : J → ℝ
  z : I → J → ℝ
  hp : ∀ a, 0 ≤ b a
  diag : ∀ i, d i i = 0
  prod : ∀ i j, E b (fun a => z i a * z j a) = V-d i j

variable {w : I → ℝ} {d : I → I → ℝ} {V : ℝ}

def distance (u : J → ℝ) (X : I → J → ℝ) (i j : I) :=
  E u (fun a => X i a * (1-X j a))

def ofBits {u : J → ℝ} (hu : Law u) (X : I → J → ℝ)
    (hx : ∀ i a, X i a = 0 ∨ X i a = 1)
    {p : ℝ} (hm : ∀ i, E u (X i) = p) (hV : p*(1-p) ≤ V) :
    Frame (Option J) (distance u X) V where
  b := fun a => a.elim (V-p*(1-p)) u
  z := fun i a => a.elim 1 (fun k => X i k-p)
  hp a := by
    cases a with
    | none => exact sub_nonneg.mpr hV
    | some k => exact hu.pos k
  diag i := by
    have h : (fun a => X i a * (1-X i a)) = fun _ => (0:ℝ) := by
      funext a
      rcases hx i a with h|h <;> simp [h]
    rw [distance,h,SignalMean.const hu]
  prod i j := by
    rw [E,Fintype.sum_option]
    change (V-p*(1-p))* (1*1) + E u (fun a => (X i a-p) * (X j a-p)) = _
    have h : (fun a => (X i a-p) * (X j a-p)) =
        fun a => X i a - X i a*(1-X j a) - p*X j a - p*X i a + p^2 := by
      funext
      ring
    rw [h,SignalMean.add,SignalMean.sub,SignalMean.sub,SignalMean.sub,
      SignalMean.mul,SignalMean.mul,hm,hm,SignalMean.const hu,distance]
    ring

omit [Fintype I] in
lemma symmetric (F : Frame J d V) (i j : I) : d i j = d j i := by
  have a := F.prod i j
  have b := F.prod j i
  have e : (fun k => F.z i k * F.z j k) = fun k => F.z j k * F.z i k := by
    funext
    ring
  rw [e,b] at a
  linarith only [a]

lemma sum_of_squares {b : J → ℝ} (hb : ∀ a, 0 ≤ b a) (z : I → J → ℝ) (v : I → ℝ) :
    0 ≤ pair v (fun i j => E b (fun a => z i a * z j a)) := by
  have h : pair v (fun i j => E b (fun a => z i a * z j a)) =
      E b (fun a => (E v (fun i => z i a))^2) := by
    unfold pair
    simp_rw [commute v b]
    simp only [SignalMean.mul,SignalMean.right,pow_two]
  rw [h]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hb a) (sq_nonneg _)

lemma distance_mean (F : Frame J d V) (hw : Law w) : pair w d ≤ V := by
  have a := sum_of_squares F.hp F.z w
  simp only [F.prod,pair,SignalMean.sub,SignalMean.const hw] at a
  exact sub_nonneg.mp a

def proj (V a b c : ℝ) := V-c-(V-a)*(V-b)/V

def residual (F : Frame J d V) (i j : I) (a : J) :=
  F.z j a - ((V-d i j)/V)*F.z i a

omit [Fintype I] in
lemma residual_prod (F : Frame J d V) (hV : 0 < V) (i j k : I) :
    E F.b (fun a => residual F i j a * residual F i k a) =
      proj V (d i j) (d i k) (d j k) := by
  let u := (V-d i j)/V
  let v := (V-d i k)/V
  have h : (fun a => residual F i j a * residual F i k a) = fun a =>
      F.z j a * F.z k a - v*(F.z i a * F.z j a) -
      u*(F.z i a * F.z k a) + u*v*(F.z i a * F.z i a) := by
    funext
    unfold residual u v
    ring
  rw [h,SignalMean.add,SignalMean.sub,SignalMean.sub,SignalMean.mul,
    SignalMean.mul,SignalMean.mul,F.prod,F.prod,F.prod,F.prod,F.diag]
  unfold u v proj
  field_simp
  ring

lemma projected_nonneg (F : Frame J d V) (hV : 0 < V)
    (hw : Law w) (z : I → I → ℝ) :
    0 ≤ tri w (fun i j k => z i j*z i k*proj V (d i j) (d i k) (d j k)) := by
  apply nonneg hw
  intro i
  have hs := sum_of_squares F.hp (fun j a => z i j * residual F i j a) w
  have he (j k : I) : (fun a => z i j * residual F i j a * (z i k * residual F i k a)) =
      fun a => z i j*z i k * (residual F i j a * residual F i k a) := by funext; ring
  simp only [he,SignalMean.mul,residual_prod F hV] at hs
  exact hs

end Frankl.Triangle
