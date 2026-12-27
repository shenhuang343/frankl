module

public import Frankl.Tilt
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Power tests, the distance term and the outer inequality

Finite reductions used in the certificates for the column count.
The analytic entropy inequalities are separate.
-/

@[expose] public section
noncomputable section
namespace Frankl.Dozen
open Finset
open Frankl.Distances (iid_mult)

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

def indexMass (n : ℕ) (w : ι → ℝ) (s : Fin n → ι) := ∏ i, w (s i)
def avoid (n : ℕ) (Y : Ω → ι → ℝ) (a : Ω) (s : Fin n → ι) := ∏ i, Y a (s i)

lemma product_sum (n : ℕ) (f : ι → ℝ) :
    (∑ i, f i)^n = ∑ s : Fin n → ι, ∏ i, f (s i) := by
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    Fintype.prod_sum (κ := fun _ : Fin n => ι) (fun _ j => f j)

lemma powers (n : ℕ) (w : ι → ℝ) (Y : Ω → ι → ℝ) (μ : Ω → ℝ) :
    ∑ a, μ a * (∑ i, w i * Y a i)^n =
      ∑ s : Fin n → ι, indexMass n w s * (∑ a, μ a * avoid n Y a s) := by
  simp only [product_sum,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun a _ => by
    unfold indexMass avoid
    ring

lemma cross_powers (n : ℕ) (w : ι → ℝ) (Y : Ω → ι → ℝ) (μ : Ω → ℝ) :
    ∑ z : Ω × Ω, (μ z.1*μ z.2) * (∑ i, w i * (Y z.1 i*Y z.2 i))^n =
      ∑ s : Fin n → ι, indexMass n w s * (∑ a, μ a * avoid n Y a s)^2 := by
  rw [powers n w (fun (z : Ω × Ω) (i : ι) => Y z.1 i*Y z.2 i)
    (fun z => μ z.1*μ z.2)]
  apply sum_congr rfl
  intro s _
  rw [← iid_mult]
  simp only [avoid,prod_mul_distrib]

/-- For missing-bit indicators Y, the score on the right is the
total missing weight of the union. No restrictions on n or on the
number of columns are needed. -/
theorem power_trial (n : ℕ) (w : ι → ℝ) (Y : Ω → ι → ℝ) (μ : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (t : ℝ) :
    2*t*(∑ a, μ a * (∑ i, w i * Y a i)^n) - t^2 ≤
      ∑ z : Ω × Ω, (μ z.1*μ z.2) * (∑ i, w i * (Y z.1 i*Y z.2 i))^n := by
  have mass : ∑ s : Fin n → ι, indexMass n w s = 1 := by
    unfold indexMass
    rw [← product_sum n w, ht, one_pow]
  rw [powers,cross_powers,← one_mul (t^2),← mass,mul_sum,sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  have hn : 0 ≤ indexMass n w s := prod_nonneg fun _ _ => hw _
  linarith only [mul_nonneg hn (sq_nonneg ((∑ a, μ a * avoid n Y a s)-t))]

theorem price_moment {G μ V D d2 k u : ℝ} (hk : 0 ≤ k) (hG : 0 ≤ G)
    (hm : 0 ≤ μ) (hv : μ ≤ V) (h2 : d2 ≤ D*μ)
    (hb : (k*D-u)*V ≤ G) : k*d2-G ≤ u*μ := by
  have h := mul_le_mul_of_nonneg_left h2 hk
  rcases le_total 0 (k*D-u) with e|e
  · linarith only [h,hb,mul_le_mul_of_nonneg_left hv e]
  · linarith only [h,hG,mul_nonpos_of_nonpos_of_nonneg e hm]

lemma price_diameter {p P D u k G : ℝ} (hp : 0 ≤ p) (h : p ≤ P)
    (hq : P ≤ 1/2) (hk : 0 ≤ k) (hG : 0 ≤ G)
    (hcheap : k*(P*(1-P)) ≤ u)
    (hbound : P*(1-P) ≤ D → (k*D-u)*(P*(1-P)) ≤ G) :
    (k*D-u)*(p*(1-p)) ≤ G := by
  have h₁ : p*(1-p) ≤ P*(1-P) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-P-p by linarith)]
  rcases le_total (k*D-u) 0 with h₂|h₂
  · exact (mul_nonpos_of_nonpos_of_nonneg h₂
      (mul_nonneg hp (show 0 ≤ 1-p by linarith))).trans hG
  by_cases hd : P*(1-P) ≤ D
  · exact (mul_le_mul_of_nonneg_left h₁ h₂).trans (hbound hd)
  have h₃ : k*D ≤ u := (mul_le_mul_of_nonneg_left (not_le.mp hd).le hk).trans hcheap
  rw [le_antisymm (sub_nonpos.mpr h₃) h₂,zero_mul]
  exact hG

lemma price_transfer {p w G k u d₂ : ℝ}
    (hw : p^2 ≤ w) (hw' : w ≤ p) (hk : 0 ≤ k) (hG : 0 ≤ G)
    {D : ℝ} (h2 : d₂ ≤ D*(p-w)) (hb : (k*D-u)*(p*(1-p)) ≤ G) :
    k*(p^2+2*(1-p)*w+d₂)-G ≤ k*p^2+u*p+(2*(1-p)*k-u)*w := by
  have h := price_moment hk hG (sub_nonneg.mpr hw') (by linarith : p-w ≤ p*(1-p)) h2 hb
  linarith only [h]

lemma marker {s r J C y T E : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (row : J ≤ C*(s-1/2)+y) (marked : J ≤ C*(s-1/2)+y+E*(1-s)-T) :
    J ≤ C*(s-1/2)+y+E*(r*(1-s))-T*r := by
  linarith only [mul_le_mul_of_nonneg_left marked hr,
    mul_le_mul_of_nonneg_left row (sub_nonneg.mpr hr')]

lemma marker_sum (ν S R J : Ω → ℝ) {Q C E T Z ε θ : ℝ}
    (hn : ∀ i, 0 ≤ ν i)
    (q : ∑ i, ν i = Q) (hc : 0 ≤ C) (he : 0 ≤ E) (ht : 0 ≤ T)
    (freq : ∑ i, ν i * S i ≤ Q*((1-ε)/2))
    (mark : Q*θ ≤ ∑ i, ν i * R i)
    (miss : ∑ i, ν i * (R i * (1-S i)) ≤ Q*ε)
    (h : ∀ i, J i ≤ C*(S i-1/2)+Z+E*(R i*(1-S i))-T*R i) :
    ∑ i, ν i * J i ≤ Q*(Z-T*θ+(E-C/2)*ε) := by
  have hg : ∑ i, ν i * J i ≤
      ∑ i, (C*(ν i*S i) + ν i*(Z-C/2) + E*(ν i*(R i*(1-S i))) - T*(ν i*R i)) := by
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (h i) (hn i)]
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,
    ← mul_sum, ← mul_sum,q] at hg
  linarith only [hg,mul_le_mul_of_nonneg_left freq hc,mul_le_mul_of_nonneg_left miss he,
    mul_le_mul_of_nonneg_left mark ht]

/-- Algebra of the necessary inequality. H is the input entropy, N the
logarithm of its normalizing sum, G the ordinary entropy gain, V the
output test mean and Y the integral of its exponential. The two test
corrections use Pout and Pin with their total cost T. -/
theorem necessary {H N G V Y Pin Pout T D J L δ : ℝ}
    {c a k u p w d A B Q Z C E M ε θ : ℝ}
    (hid : H = N - D) (hsize : N = L-δ)
    (gibbs : G + Z*H + V ≤ N + Y-1)
    (output : V = c+a*p*(2-p)-k*(p^2+2*(1-p)*w+d)+Pout)
    (powers : Pin-T ≤ Pout)
    (price : k*(p^2+2*(1-p)*w+d)-G ≤ k*p^2+u*p+(2*(1-p)*k-u)*w)
    (account : J = Y + Z*D + (2*(1-p)*k-u)*w - Pin - A-B*p)
    (rows : J ≤ Q*(C-M*θ+E*ε)) :
    1+c+a*p*(2-p)-k*p^2-u*p-T ≤
      (1-Z)*(L-δ) + A+B*p + Q*(C-M*θ+E*ε) := by
  rw [hid,hsize] at gibbs
  linarith only [gibbs,output,powers,price,account,rows]

lemma interpolation {t p q r h A B u v z : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (hh : 0 ≤ h)
    (hx : -(q-p)*((r*(q-p))+(B-A)) ≤ 4*h)
    (hp : h < u - r*p^2 - A*p)
    (hq : h < v - r*q^2 - B*q) (defz : z = (1-t)*p+t*q) :
    0 < (1-t)*u+t*v-r*z^2-((1-t)*A+t*B)*z := by
  have hi : h < (1-t)*(u - r*p^2-A*p) + t*(v-r*q^2-B*q) := by
    rcases hu.eq_or_lt with h'|h'
    · rw [h']; simpa using hq
    linarith only [mul_lt_mul_of_pos_left hp (sub_pos.mpr h'),
      mul_le_mul_of_nonneg_left hq.le ht]
  have hx' := mul_le_mul_of_nonneg_left hx (mul_nonneg ht (sub_nonneg.mpr hu))
  have qe := mul_nonneg hh (sq_nonneg (2*t-1))
  rw [defz]
  linarith only [hi,hx',qe]

lemma integer_count {N m D d : ℝ} (hn : 0 < N) (hm : 0 < m)
    (h : D = d+1) (h₁ : D/m < 1/N+(1-1/N)*(1/m)) :
    1+N*d < m := by
  rw [h] at h₁
  field_simp at h₁
  linarith

end Frankl.Dozen
