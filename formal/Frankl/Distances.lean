module

public import Frankl.Intrinsic

/-!
# A second moment of half-disagreement distances

The induction accepts arbitrary finite subsets with unnormalized
weights. The last part verifies its hypotheses for columns of fixed
frequency on a finite probability space.
-/

@[expose] public section
noncomputable section
namespace Frankl.Distances
open Finset

def phi (p x : ℝ) := x * (x - (1 - 2*p))

lemma diameter_step {p d e f : ℝ}
    (hd : d ≤ p) (hm : 3*(1-p)/5 ≤ d)
    (he : e ≤ d) (hf : f ≤ d)
    (ht : d ≤ e+f) (hs : d+e+f ≤ 1) :
    phi p e + phi p f ≤ p*(3*p-1) := by
  calc
    _ ≤ phi p d + phi p (e+f-d) := by
      unfold phi
      linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hf)]
    _ ≤ phi p d + phi p (1-2*d) := by
      have h1 : 0 ≤ 1-2*d-(e+f-d) := by linarith
      have h2 : 0 ≤ (1-2*d)+(e+f-d)-(1-2*p) := by linarith
      unfold phi
      linarith only [mul_nonneg h1 h2]
    _ ≤ _ := by
      have h : 0 ≤ 5*d+3*p-3 := by linarith
      unfold phi
      linarith only [mul_nonneg (sub_nonneg.mpr hd) h]

lemma small_coefficient {p : ℝ} (hp : 2/5 ≤ p) :
    0 ≤ 3*(1-p)/5-(1-2*p) ∧
    2*(3*(1-p)/5-(1-2*p))*(p*(1-p)) ≤ p*(3*p-1) := by
  have a : 0 ≤ p := by linarith
  have b : 0 ≤ 14*p^2-3*p-1 := by nlinarith
  exact ⟨by linarith, by linarith only [mul_nonneg a b]⟩

variable {ι : Type*} [DecidableEq ι]

def row (w : ι → ℝ) (d : ι → ι → ℝ) (s : Finset ι) (i : ι) :=
  ∑ j ∈ s, w j * d i j

def energy (w : ι → ℝ) (d : ι → ι → ℝ) (s : Finset ι) :=
  ∑ i ∈ s, w i * row w d s i

lemma erase_energy (w : ι → ℝ) (d : ι → ι → ℝ)
    (s : Finset ι) {i : ι} (hi : i ∈ s) (hz : w i = 0) :
    energy w d s = energy w d (s.erase i) := by
  have hx (j : ι) : row w d s j = row w d (s.erase i) j := by
    simpa only [row,hz,zero_mul,add_zero] using
      (sum_erase_add s (fun k => w k * d j k) hi).symm
  unfold energy
  simp only [hx]
  simpa only [hz,zero_mul,add_zero] using
    (sum_erase_add s (fun k => w k * row w d (s.erase i) k) hi).symm

lemma pair_transfer (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    {w v : ι → ℝ} {t : ℝ}
    (hm : ∀ k, w k = v k + (if i=k then t else 0) + (if j=k then t else 0))
    (d : ι → ι → ℝ) (hs : ∀ k l, d k l = d l k) :
    energy w d s = energy v d s +
      t*(row w d s i + row w d s j + (row v d s i + row v d s j)) := by
  have hw (k : ι) : row w d s k = row v d s k + t*d i k + t*d j k := by
    simp only [row,hm,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,hi,hj,ite_true]
    rw [hs k i, hs k j]
  have hx (k : ι) : w k * row w d s k =
      v k * row v d s k + t * (v k * d i k) + t * (v k * d j k) +
      ((if i=k then t else 0) * row w d s k) +
      ((if j=k then t else 0) * row w d s k) := by
    rw [hm k,add_mul,add_mul,hw k]
    ring
  unfold energy
  simp only [hx,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,hi,hj,ite_true,← mul_sum]
  unfold row
  ring

lemma pair_drop (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (hw' : w i ≤ w j)
    (d : ι → ι → ℝ) (hs : ∀ k l, d k l = d l k) {B : ℝ}
    (hp : ∀ k ∈ s, d i k + d j k ≤ B)
    (h : ∀ v : ι → ℝ, (∀ k, 0 ≤ v k) →
        2*energy v d (s.erase i) ≤ B*(∑ k ∈ s.erase i, v k)^2) :
    2*energy w d s ≤ B*(∑ k ∈ s, w k)^2 := by
  let t := w i
  let v k := w k - (if i=k then t else 0) - (if j=k then t else 0)
  have h0 : v i = 0 := by simp [v,t,Ne.symm hne]
  have hv (k : ι) : 0 ≤ v k := by
    by_cases hk : i=k
    · rw [← hk,h0]
    by_cases hjk : j=k
    · rw [← hjk]
      simpa [v,t,hne] using sub_nonneg.mpr hw'
    simpa [v,hk,hjk] using hw k
  have hm (k : ι) : w k = v k + (if i=k then t else 0) + (if j=k then t else 0) := by
    unfold v
    ring
  have ha (x : ι → ℝ) (hx : ∀ a, 0 ≤ x a) :
      row x d s i + row x d s j ≤ B * (∑ k ∈ s, x k) := by
    unfold row
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro k hk
    rw [← mul_add,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hp k hk) (hx k)
  have he : 2*energy v d s ≤ B*(∑ k ∈ s, v k)^2 := by
    rw [erase_energy v d s hi h0, ← sum_erase_add s v hi,h0,add_zero]
    exact h v hv
  have hsum : (∑ k ∈ s, w k) = (∑ k ∈ s, v k) + t + t := by
    simp only [hm,sum_add_distrib,sum_ite_eq,hi,hj,ite_true]
  rw [pair_transfer s hi hj hm d hs,hsum]
  have ht : 0 ≤ t := hw i
  linarith only [he, mul_le_mul_of_nonneg_left
    (add_le_add ((ha w hw).trans_eq (congrArg (B * ·) hsum)) (ha v hv)) ht]


theorem distance_bound {p : ℝ} (hp : 2/5 ≤ p)
    (hp' : p < 1) (d : ι → ι → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0)
    (hn : ∀ i j, 0 ≤ d i j) (hc : ∀ i j, d i j ≤ p)
    (ht : ∀ i j k, d i j ≤ d i k + d j k)
    (hu : ∀ i j k, d i j + d i k + d j k ≤ 1)
    (mean : ∀ s w, (∀ k, 0 ≤ w k) → energy w d s ≤ p*(1-p)*(∑ j ∈ s, w j)^2)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2*energy w (fun i j => phi p (d i j)) s ≤ p*(3*p-1)*(∑ j ∈ s, w j)^2 := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h0|h0
    · simp [h0,energy]
    obtain ⟨⟨i,j⟩,hij,hmax⟩ := (s ×ˢ s).exists_max_image
      (fun pair => d pair.1 pair.2) (h0.product h0)
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have hD (i' j' : ι) (hi' : i' ∈ s) (hj' : j' ∈ s) : d i' j' ≤ d i j :=
      hmax (i',j') (mem_product.mpr ⟨hi',hj'⟩)
    let D := fun u v => phi p (d u v)
    let B := p*(3*p-1)
    have hsym (u v : ι) : D u v = D v u := congrArg (phi p) (hs u v)
    rcases le_total (3*(1-p)/5) (d i j) with hlarge|hsmall
    · have hne : i ≠ j := by
        intro heq
        rw [heq,hd] at hlarge
        linarith
      have hpairs (k : ι) (hk : k ∈ s) : D i k + D j k ≤ B :=
        diameter_step (hc i j) hlarge (hD i k hi hk) (hD j k hj hk)
          (ht i j k) (hu i j k)
      rcases le_total (w i) (w j) with h₁|h₂
      · exact pair_drop s hi hj hne w hw h₁ D hsym hpairs (ih _ (erase_ssubset hi))
      · exact pair_drop s hj hi hne.symm w hw h₂ D hsym
          (fun k hk => (add_comm ..).trans_le (hpairs k hk)) (ih _ (erase_ssubset hj))
    · let r := 3*(1-p)/5-(1-2*p)
      have bound : energy w D s ≤ r*energy w d s := by
        unfold energy
        rw [mul_sum]
        apply sum_le_sum
        intro u hu'
        rw [mul_left_comm r]
        apply mul_le_mul_of_nonneg_left _ (hw u)
        unfold row
        rw [mul_sum]
        apply sum_le_sum
        intro v hv'
        rw [mul_left_comm r]
        apply mul_le_mul_of_nonneg_left _ (hw v)
        have ht' : d u v - (1-2*p) ≤ r := sub_le_sub_right
          ((hD u v hu' hv').trans hsmall) _
        rw [mul_comm r]
        exact mul_le_mul_of_nonneg_left ht' (hn u v)
      obtain ⟨hr,hb'⟩ := small_coefficient hp
      have h1 := bound.trans (mul_le_mul_of_nonneg_left (mean s w hw) hr)
      have h2 := mul_le_mul_of_nonneg_right hb' (sq_nonneg (∑ i ∈ s, w i))
      change 2*energy w D s ≤ _
      unfold r at h1
      linarith only [h1,h2]

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → ι → ℝ} {p : ℝ}

structure Columns (μ : Ω → ℝ) (X : Ω → ι → ℝ) (p : ℝ) : Prop where
  nn : ∀ a, 0 ≤ μ a
  prob : ∑ a, μ a = 1
  bit : ∀ a i, X a i = 0 ∨ X a i = 1
  freq : ∀ i, ∑ a, μ a * X a i = p

def dist (μ : Ω → ℝ) (X : Ω → ι → ℝ) (i j : ι) :=
  ∑ a, μ a * (X a i * (1-X a j))

omit [DecidableEq ι] in
lemma dist_symm (h : Columns μ X p) (i j : ι) :
    dist μ X i j = dist μ X j i := by
  have eq : dist μ X i j - dist μ X j i =
      (∑ a, μ a * X a i) - ∑ a, μ a * X a j := by
    unfold dist
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h.freq, h.freq] at eq
  linarith

omit [DecidableEq ι] in
lemma dist_triangle (h : Columns μ X p) (i j k : ι) :
    dist μ X i j ≤ dist μ X i k + dist μ X j k := by
  rw [dist_symm h j k]
  unfold dist
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro a _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.nn a)
  rcases h.bit a i with hx|hx <;> rcases h.bit a j with hy|hy <;>
    rcases h.bit a k with hz|hz <;> norm_num [hx,hy,hz]

omit [DecidableEq ι] in
lemma dist_perimeter (h : Columns μ X p) (i j k : ι) :
    dist μ X i j + dist μ X i k + dist μ X j k ≤ 1 := by
  rw [dist_symm h i k, ← h.prob]
  unfold dist
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [← mul_add, ← mul_add]
  rcases h.bit a i with hx|hx <;> rcases h.bit a j with hy|hy <;>
    rcases h.bit a k with hz|hz <;> norm_num [hx,hy,hz,h.nn a]

omit [DecidableEq ι] in
lemma dist_moment (h : Columns μ X p) (s : Finset ι) (w : ι → ℝ) :
    energy w (dist μ X) s =
      p*(1-p)*(∑ i ∈ s, w i)^2 -
      ∑ a, μ a * ((∑ i ∈ s, w i * X a i) - p*(∑ i ∈ s, w i))^2 := by
  let T := ∑ i ∈ s, w i
  let r (a : Ω) := ∑ i ∈ s, w i * X a i
  have av : ∑ a, μ a*r a = p*T := by
    unfold r
    simp only [mul_sum]
    rw [sum_comm]
    unfold T
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i _
    simp only [mul_left_comm (μ _), ← mul_sum, h.freq, mul_comm p]
  have prod : energy w (dist μ X) s = ∑ a, μ a * (r a * (T-r a)) := by
    have step (i : ι) :
        row w (dist μ X) s i = ∑ a, μ a * (X a i * (T-r a)) := by
      simp only [row,dist,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      unfold T r
      rw [← sum_sub_distrib, mul_sum, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    unfold energy
    simp only [step,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro a _
    conv_rhs => rhs; lhs; unfold r
    rw [sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [prod]
  change _ = p*(1-p)*T^2 - ∑ a, μ a*(r a-p*T)^2
  apply eq_sub_of_add_eq
  rw [← sum_add_distrib]
  calc
    _ = ∑ a, ((1-2*p)*T*(μ a*r a) + (p*T)^2*μ a) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, av,h.prob]; ring

theorem column_bound (h : Columns μ X p) (hp : 2/5 ≤ p) (hu : p < 1)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    2*energy w (fun i j => phi p (dist μ X i j)) s ≤ p*(3*p-1)*(∑ i ∈ s, w i)^2 := by
  apply distance_bound hp hu (dist μ X) (dist_symm h) _ _ _
    (dist_triangle h) (dist_perimeter h) _ s w hw
  · intro i
    apply sum_eq_zero
    intro a _
    rcases h.bit a i with hi|hi <;> simp [hi]
  · intro i j
    apply sum_nonneg
    intro a _
    apply mul_nonneg (h.nn a)
    rcases h.bit a i with hi|hi <;> rcases h.bit a j with hj|hj <;> norm_num [hi,hj]
  · intro i j
    rw [← h.freq i]
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (h.nn a)
    rcases h.bit a i with hi|hi <;> rcases h.bit a j with hj|hj <;> norm_num [hi,hj]
  · intro t v _
    rw [dist_moment h]
    exact sub_le_self _ (sum_nonneg fun a _ => mul_nonneg (h.nn a) (sq_nonneg _))


omit [DecidableEq ι] in
lemma adjoint_square (s : Finset ι) (w : ι → ℝ)
    (Y : Ω → ι → ℝ) (μ : Ω → ℝ) :
    (∑ a, μ a * (∑ i ∈ s, w i * Y a i)^2) =
    energy w (fun i j => ∑ a, μ a * (Y a i * Y a j)) s := by
  have aux (i : ι) : row w (fun i j => ∑ a, μ a*(Y a i*Y a j)) s i =
      ∑ a, μ a*(Y a i*(∑ j ∈ s, w j*Y a j)) := by
    simp only [row,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold energy
  simp only [aux, mul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl ?_
  intro a _
  rw [sq,sum_mul,mul_sum]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def hit (p : ℝ) (X : Ω → ι → ℝ) (x : Ω × Ω) (i : ι) : ℝ :=
  (1-p) - (1-X x.1 i)*(1-X x.2 i)

lemma iid_mult (μ Y : Ω → ℝ) :
    ∑ z : Ω × Ω, (μ z.1*μ z.2)*(Y z.1*Y z.2) = (∑ a, μ a*Y a)^2 := by
  rw [Fintype.sum_prod_type,sq,sum_mul]
  refine sum_congr rfl ?_
  intro a _
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

omit [DecidableEq ι] in
lemma hit_kernel (h : Columns μ X p) (i j : ι) :
    ∑ z : Ω × Ω, (μ z.1*μ z.2)*(hit p X z i * hit p X z j) =
    phi p (dist μ X i j) - dist μ X i j + 2*p*(1-p)^2 := by
  let v := 1-p
  let y (k : ι) (a : Ω) := 1-X a k
  let r (a : Ω) := y i a*y j a
  let s (z : Ω × Ω) := μ z.1*μ z.2
  have tot : ∑ z, s z = 1 := by
    simp only [s,Fintype.sum_prod_type,← mul_sum,h.prob,mul_one]
  have avg (k : ι) : ∑ a, μ a*y k a = v := by
    simp only [y,mul_sub,mul_one,sum_sub_distrib,h.prob,h.freq,v]
  have pair : ∑ a, μ a*r a = v - dist μ X i j := by
    rw [← avg j]
    unfold dist
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold r y; ring
  calc
    _ = ∑ z : Ω × Ω, (v^2*s z -
          v*(s z*(y i z.1*y i z.2)) - v*(s z*(y j z.1*y j z.2)) +
          s z*(r z.1*r z.2)) := by
      exact sum_congr rfl fun _ _ => by unfold hit r s v y; ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,tot]
      unfold s
      rw [iid_mult μ (y i), iid_mult μ (y j), iid_mult μ r, avg, avg, pair]
      unfold phi v
      ring

/-- With weights of total one, the inner sum in the left-hand side is
the score of the union of the two rows minus their common point frequency.
The second summand on the right is the input score variance. -/
theorem union_variance (h : Columns μ X p) (hp : 2/5 ≤ p) (hu : p < 1)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) :
    (∑ z : Ω × Ω, μ z.1*μ z.2 * (∑ i ∈ s, w i*hit p X z i)^2) ≤
      p*(4*p^2-3*p+1)/2 + ∑ a, μ a*((∑ i ∈ s, w i*X a i)-p)^2 := by
  rw [adjoint_square]
  let g := fun i j => phi p (dist μ X i j)
  have rel : energy w (fun i j => g i j - dist μ X i j + 2*p*(1-p)^2) s =
      energy w g s - energy w (dist μ X) s + 2*p*(1-p)^2 := by
    unfold energy
    rw [← sum_sub_distrib]
    have aux : 2*p*(1-p)^2 = (∑ i ∈ s, w i * (2*p*(1-p)^2)) := by
      rw [← sum_mul,hw1,one_mul]
    conv_rhs => rhs; rw [aux]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold row
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    rw [← aux]
  simp_rw [hit_kernel h]
  rw [rel]
  have cb := column_bound h hp hu s w hw
  change 2 * energy w g s ≤ _ at cb
  have cm := dist_moment h s w
  rw [hw1,one_pow,mul_one] at cb
  rw [hw1,one_pow,mul_one,mul_one] at cm
  linarith only [cb,cm]

end Frankl.Distances
