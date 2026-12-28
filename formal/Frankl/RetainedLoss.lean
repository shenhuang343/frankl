module

public import Frankl.ZeroEvent

/-!
# An internal-row price leaving a complete divergence for later edges
-/
@[expose] public section
noncomputable section
namespace Frankl.RetainedLoss
open Finset Real Information ZeroEvent

variable {α : Type*} [DecidableEq α] {F G H K : Finset (Finset α)}
  {X Y U V T W : Finset α} {a b c i j k x : α}

theorem factor {y : ℝ} (x v : ℝ) (h : 0 < y) :
    loss x (exp (-v)*y)+(1-exp (-v))*y-v*x = loss x y := by
  unfold loss term
  rw [log_mul (exp_pos _).ne' h.ne',log_exp]
  ring

variable {ι : Type*} [DecidableEq ι] {A R : Finset ι} {p y g f : ι → ℝ}

def change (A : Finset ι) (v : ℝ) (y : ι → ℝ) (i : ι) :=
  if i ∈ A then exp (-v)*y i else y i

lemma point {v z t : ℝ} (hy : ∀ i ∈ R, 0 < y i) (hg : ∀ i ∈ R, 0 ≤ g i)
    (hz : ∀ i ∈ A, z ≤ (1-exp (-v))*y i+g i+t*f i)
    {i : ι} (hi : i ∈ R) :
    loss (p i) (change A v y i) + (if i ∈ A then z-t*f i-v*p i else 0) ≤
      loss (p i) (y i)+g i := by
  unfold change
  split_ifs with h
  · linarith only [factor (p i) v (hy i hi),hz i h]
  · linarith only [hg i hi]

theorem remaining {v t z P B : ℝ} {n : ℕ}
    (sub : A ⊆ R) (many : n ≤ A.card) (hv : 0 ≤ v) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hy : ∀ i ∈ R, 0 < y i) (hg : ∀ i ∈ R, 0 ≤ g i)
    (b : ∀ i ∈ A, z ≤ (1-exp (-v))*y i+g i+t*f i)
    (out : ∑ i ∈ A, p i ≤ P) (inp : ∑ i ∈ A, f i ≤ B) :
    (∑ i ∈ R, loss (p i) (change A v y i)) + (n*z-t*B-v*P) ≤
      ∑ i ∈ R, (loss (p i) (y i)+g i) := by
  have a : (n:ℝ) ≤ A.card := Nat.cast_le.mpr many
  have w := sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_right a hz)
    (mul_le_mul_of_nonneg_left inp ht)) (mul_le_mul_of_nonneg_left out hv)
  have q : R.filter (· ∈ A) = A := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
  have h := sum_le_sum (s:=R) (fun i hi => point (p:=p) hy hg b hi)
  rw [sum_add_distrib,← sum_filter,q,sum_sub_distrib,sum_sub_distrib,
    sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at h
  exact (add_le_add_right w _).trans h

theorem certificate {ν V G : Finset α → ℝ} {I : Finset α}
    {m M s v t z L Xcap : ℝ} {n : ℕ}
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (he : ∅ ∈ F) (hν : ∀ A ∈ F, 0 ≤ ν A)
    (sub : H ⊆ (avoid F I).erase ∅) (hn : n ≤ H.card)
    (hm : 0 ≤ m) (hM : m ≤ M) (hs : 0 ≤ s) (hL : s*ν ∅ = L)
    (hx : ∑ A ∈ avoid F I, ν A ≤ Xcap)
    (hv : 0 ≤ v) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (hV : ∀ A ∈ F.erase ∅, 0 < V A) (hG : ∀ A ∈ F.erase ∅, 0 ≤ G A)
    (b : ∀ A ∈ H, z ≤ (1-exp (-v))*V A+G A+t*(s*ν A)) :
    (∑ A ∈ F.erase ∅, loss (m*output F ν A) (change H v V A)) +
      (n*z-t*(s*Xcap-L)-v*(M*Xcap^2)) ≤
      ∑ A ∈ F.erase ∅, (loss (m*output F ν A) (V A)+G A) := by
  have sub' : H ⊆ avoid F I := fun _ h => mem_of_mem_erase (sub h)
  have sub'' : H ⊆ F.erase ∅ := fun _ h =>
    mem_erase.mpr ⟨(mem_erase.mp (sub h)).1,(mem_avoid.mp (sub' h)).1⟩
  exact remaining (p:=fun A => m*output F ν A) (f:=fun A => s*ν A)
    sub'' hn hv ht hz hV hG b (output_bound hc hν sub' hm hM hx)
    (input_bound he hν sub hs hL hx)

/-- A merge retains the entire divergence at its new reference. Its
    parameter may differ from those used inside the merged blocks. -/
theorem merge {J : Type*} [Fintype J] {a η : ℝ} {r V q : J → ℝ}
    (he : η ≤ 1) (hr : ∀ j, 0 ≤ r j) (hq : ∀ j, 0 < q j)
    (one : ∑ j, q j = 1) (norm : ∀ j, log (V j) = log a+(1-η)*log (q j)) :
    (∑ j, V j)-a+loss (∑ j, r j) a ≤
      (∑ j, loss (r j) (V j))+η*((∑ j, r j)*log (∑ j, r j)-∑ j, r j*log (r j)) := by
  have l := log_sum hr (fun j => (hq j).le) (fun j _ => hq j)
  rw [one] at l
  have z := mul_le_mul_of_nonneg_left l (sub_nonneg.mpr he)
  have e : (∑ j, loss (r j) (V j)) = (∑ j, V j)-(∑ j, r j)-
      (∑ j, r j)*log a + η*(∑ j, r j*log (r j))+(1-η)*(∑ j, term (r j) (q j)) := by
    simp only [sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold loss term
    rw [norm]
    ring
  rw [e]
  unfold loss term at *
  rw [log_one] at z
  linarith only [z]

/-- The log form of the norm and the probabilities for the preceding step. -/
theorem norm_ready {J : Type*} [Fintype J] [Nonempty J] {η : ℝ} {V : J → ℝ}
    (he : η < 1) (_hv : ∀ j, 0 < V j) :
    let u := fun j => exp (log (V j)/(1-η))
    let b := ∑ j, u j
    let q := fun j => u j/b
    let a := exp ((1-η)*log b)
    (∀ j, 0 < q j) ∧ (∑ j, q j) = 1 ∧
      ∀ j, log (V j) = log a+(1-η)*log (q j) := by
  intro u b q a
  have ub (j) : 0 < u j := exp_pos _
  have hb : 0 < b := sum_pos (fun j _ => ub j) univ_nonempty
  refine ⟨fun j => div_pos (ub j) hb,?_,fun j => ?_⟩
  · change (∑ j, u j/b) = 1
    rw [← sum_div]
    exact div_self hb.ne'
  · unfold q a
    rw [log_exp,log_div (ub j).ne' hb.ne']
    unfold u
    rw [log_exp,mul_sub,mul_div_cancel₀ _ (sub_pos.mpr he).ne']
    ring

/-- Only the part of the prefix credit below the baseline entropy needs
    the large coefficient. The remainder is bounded by the adjustment. -/
lemma rebate {a h t l d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hl : l ≤ h) :
    a*l+min a d*(t-l) ≤ a*h+d*max 0 (t-h) := by
  have z : 0 ≤ min a d := le_min ha hd
  have t1 := mul_le_mul_of_nonneg_right (min_le_left a d) (sub_nonneg.mpr hl)
  have t2 := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (t-h)) z
  have t3 := mul_le_mul_of_nonneg_right (min_le_right a d) (le_max_left (0:ℝ) (t-h))
  linarith only [t1,t2,t3]

lemma middle {x y a b u v η k ℓ : ℝ} (he : η ≤ 1) (hk : 0 ≤ k)
    (input : u ≤ x) (output : v ≤ y) (pos : 0 ≤ η) (bound : a*x ≤ y-ℓ*x) :
    η*v + k*u + ((1-η)*a-η*ℓ-k+b)*x ≤ y-ℓ*x+b*x := by
  linarith only [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left output pos,mul_le_mul_of_nonneg_left input hk]

/-- Nonempty children of a block. Missing children are left out. -/
structure Shape {J : Type*} [Fintype J] (V q : J → ℝ) (a η : ℝ) : Prop where
  pos : 0 < a
  vpos : ∀ j, 0 < V j
  qpos : ∀ j, 0 < q j
  one : ∑ j, q j = 1
  scale : ∀ j, log (V j) = log a+(1-η)*log (q j)

section
variable {J : Type*} [Fintype J] {V q r : J → ℝ} {a η μ : ℝ}

theorem obtain_shape [Nonempty J] (he : η < 1) (hv : ∀ j, 0 < V j) :
    ∃ a q, Shape V q a η := by
  obtain ⟨pos,one,norm⟩ := norm_ready he hv
  exact ⟨_,_,⟨exp_pos _,hv,pos,one,norm⟩⟩

lemma young {s t u : ℝ} (hs : 0 < s) (ht : 0 < t) (hl : 0 ≤ u) (hu : u ≤ 1) :
    exp (u*log s+(1-u)*log t) ≤ u*s+(1-u)*t := by
  let w := u*log s+(1-u)*log t
  have step (x : ℝ) (hx : 0 < x) : exp w*(log x-w+1) ≤ x := by
    have y := mul_le_mul_of_nonneg_left (add_one_le_exp (log x-w)) (exp_pos w).le
    rwa [← exp_add,add_sub_cancel,exp_log hx] at y
  have l := mul_le_mul_of_nonneg_left (step s hs) hl
  have d := mul_le_mul_of_nonneg_left (step t ht) (sub_nonneg.mpr hu)
  change exp w ≤ _
  have e : exp w = u*(exp w*(log s-w+1))+(1-u)*(exp w*(log t-w+1)) := by
    unfold w
    ring
  exact e.le.trans (add_le_add l d)

lemma root_le_one {x : ℝ} (hp : 0 < x) (hx : x ≤ 1) (he : 0 ≤ η) :
    exp (η*log x) ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos he (log_nonpos hp.le hx))

lemma at_most_one (h : Shape V q a η) (i : J) : q i ≤ 1 := by
  rw [← h.one]
  exact single_le_sum (f:=q) (fun j _ => (h.qpos j).le) (mem_univ i)

lemma dual_term (h : Shape V q a η) (hl : 0 ≤ η) (he : η ≤ 1)
    (j : J) {w : ℝ} (hw : 0 < w) :
    exp (η*log w)*V j ≤ a*(η*w+(1-η)*q j) := by
  have l := mul_le_mul_of_nonneg_left (young hw (h.qpos j) hl he) h.pos.le
  refine le_trans (le_of_eq ?_) l
  rw [← exp_log (h.vpos j),h.scale,← exp_add,
      ← exp_log h.pos,log_exp,← exp_add]
  congr 1
  ring

/-- A subset of the children can be charged with any positive shares.
    The exponent can be weakened consistently across several levels. -/
theorem partial_dual (h : Shape V q a η) (hl : 0 ≤ η) (he : η ≤ 1)
    (hu : η ≤ μ) {L : Finset J} (hr : ∀ j ∈ L, 0 < r j)
    (sum : ∑ j ∈ L, r j ≤ 1) :
    (∑ j ∈ L, exp (μ*log (r j))*V j) ≤ a := by
  have hh : (∑ j ∈ L, q j) ≤ 1 := by
    conv_rhs => rw [← h.one]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (h.qpos j).le)
  calc
    _ ≤ ∑ j ∈ L, a*(η*r j+(1-η)*q j) := by
      apply sum_le_sum
      intro j hj
      have p := hr _ hj
      have u : r j ≤ 1 := (single_le_sum (f:=r) (fun k hk => (hr k hk).le) hj).trans sum
      have e := mul_le_mul_of_nonpos_right hu (log_nonpos p.le u)
      exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr e) (h.vpos j).le).trans
        (dual_term h hl he j p)
    _ ≤ a := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      have f := mul_le_mul_of_nonneg_left sum hl
      have g := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr he)
      exact mul_le_of_le_one_right h.pos.le (by linarith only [f,g])

theorem equality (h : Shape V q a η) :
    (∑ j, exp (η*log (q j))*V j) = a := by
  have e (j) : exp (η*log (q j))*V j = a*q j := by
    rw [← exp_log (h.vpos j),h.scale,← exp_add]
    rw [show η*log (q j)+(log a+(1-η)*log (q j)) = log a+log (q j) by ring,
      exp_add,exp_log h.pos,exp_log (h.qpos j)]
  simp only [e,← mul_sum,h.one,mul_one]
end

section
variable {J : Type*} [Fintype J] {V q r : J → ℝ} {a η μ : ℝ}

/-- Pass a mass budget up a tree. Each child has already paid for its
    own selected leaves, using the same exponent μ. -/
theorem lift_budget (h : Shape V q a η) (hl : 0 ≤ η) (he : η ≤ 1)
    (hu : η ≤ μ) {L : Finset J} {W : ℝ} (hw : 0 < W)
    (hr : ∀ j ∈ L, 0 < r j) (sum : ∑ j ∈ L, r j ≤ W)
    {c : J → ℝ} (cost : ∀ j ∈ L, c j ≤ exp (μ*log (r j))*V j) :
    (∑ j ∈ L, c j) ≤ exp (μ*log W)*a := by
  have budget : ∑ j ∈ L, r j/W ≤ 1 := by
    rw [← sum_div,div_le_iff₀ hw,one_mul]
    exact sum
  have h1 := partial_dual h hl he hu (r:=fun j => r j/W)
    (fun j hj => div_pos (hr j hj) hw) budget
  have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (μ*log W)).le
  rw [mul_sum] at h2
  refine le_trans (sum_le_sum fun j hj => (cost j hj).trans (le_of_eq ?_)) h2
  rw [← mul_assoc,← exp_add,log_div (hr j hj).ne' hw.ne']
  congr 2
  ring

def unitGain (V : J → ℝ) (a : ℝ) := (∑ j, V j)-a

theorem gain_form (h : Shape V q a η) :
    unitGain V a = ∑ j, (1-exp (η*log (q j)))*V j := by
  simp only [sub_mul,one_mul,sum_sub_distrib,equality h,unitGain]

/-- Use the optimal linear form for the combined pair on each individual
    pair. This avoids separate differentiability claims at the axes. -/
theorem parallel {I : Type*} [Fintype I] {Y w : I → J → ℝ} {b d : I → ℝ}
    (h : Shape V q a η) (hl : 0 ≤ η) (he : η ≤ 1)
    (shape : ∀ i, Shape (Y i) (w i) (b i) η)
    (hd : ∀ i, 0 ≤ d i) (fits : ∀ j, ∑ i, d i * Y i j ≤ V j) :
    ∑ i, d i * unitGain (Y i) (b i) ≤ unitGain V a := by
  let z := fun j => 1-exp (η*log (q j))
  have hz (j) : 0 ≤ z j :=
    sub_nonneg.mpr (root_le_one (h.qpos j) (at_most_one h j) hl)
  have use (i) : unitGain (Y i) (b i) ≤ ∑ j, z j*Y i j := by
    have t := partial_dual (shape i) hl he le_rfl (r:=q)
      (fun j _ => h.qpos j) h.one.le
    simp only [z,sub_mul,one_mul,sum_sub_distrib,unitGain]
    exact sub_le_sub_left t _
  rw [gain_form h]
  calc
    _ ≤ ∑ i, d i*(∑ j, z j*Y i j) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (use i) (hd i)
    _ = ∑ j, z j*(∑ i, d i*Y i j) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (fits j) (hz j)
end

end Frankl.RetainedLoss
