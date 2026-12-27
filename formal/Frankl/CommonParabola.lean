module
public import Frankl.CommonBlocks

/-!
# A quadratic majorant of the independent entropy defect

The parabola passes through zero and is tangent at one half. The
third derivative of the defect is negative. Entropy is in nats.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonParabola
open Real Set SignalGram SignalChain SignalRolle

def A : ℝ := 8*log 2-5*log 3
def B : ℝ := 4*log 3-6*log 2
def κ : ℝ := (3/4)*log 3-log 2
def Q (x : ℝ) := x*(B+A*x)

lemma constants : A = log (256/243) ∧ B = 2*log (9/8) := by
  have a : (256:ℝ)/243 = 2^8/3^5 := by norm_num
  have b : (9:ℝ)/8 = 3^2/2^3 := by norm_num
  unfold A B
  rw [a,b,log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),
    log_pow,log_pow,log_pow,log_pow]
  norm_num
  ring

lemma posA : 0 < A := constants.1.symm ▸ log_pos (by norm_num)
lemma posB : 0 < B := by
  rw [constants.2]
  exact mul_pos (by norm_num) (log_pos (by norm_num))

lemma at_half : deficit (1/2) (1/2) = κ ∧ d₁ (1/2) = B+A := by
  have a : log (1-(1:ℝ)/2) = -log 2 := by
    rw [show 1-(1:ℝ)/2=2⁻¹ by norm_num,log_inv]
  have b : log (1+(1:ℝ)/2) = log 3-log 2 := by
    rw [show 1+(1:ℝ)/2=3/2 by norm_num,log_div (by norm_num) (by norm_num)]
  change SignalChain.diagonal (1/2) = κ ∧ _
  rw [diagonal_formula (by norm_num)]
  unfold d₁ κ A B
  rw [a,b]
  constructor <;> ring

lemma kappa : κ = log 2-binEntropy (1/4) := by
  rw [← at_half.1,deficit,show (1:ℝ)/2*(1/2)=1/4 by norm_num,one_div,binEntropy_two_inv]
  ring

private lemma between {f g : ℝ → ℝ} (d : Step f g) {x y : ℝ}
    (hx : 0 < x) (xy : x < y) (hy : y < 1) (l : f x=0) (r : f y=0) :
    ∃ c ∈ Ioo x y, g c=0 := by
  refine exists_hasDerivAt_eq_zero xy ?_ (l.trans r.symm) ?_
  · exact fun _ h => (d _ ⟨hx.trans_le h.1,h.2.trans_lt hy⟩).continuousAt.continuousWithinAt
  · exact fun _ h => d _ ⟨hx.trans h.1,h.2.trans hy⟩

private lemma ordered {f g u v : ℝ → ℝ} (d : Step f g) (d₁ : Step g u) (d₂ : Step u v)
    (c : ContinuousOn f (Icc 0 1)) (l : f 0=0) (pos : ∀ x ∈ Ioo (0:ℝ) 1, 0 < v x)
    {a b : ℝ} (ha : 0 < a) (ab : a < b) (hb : b < 1)
    (z : f a=0) (w : f b=0) (s : g a=0 ∨ g b=0) : False := by
  have a1 := ab.trans hb
  obtain ⟨i,⟨i0,ia⟩,u₁⟩ := exists_hasDerivAt_eq_zero (f':=g) ha
    (c.mono (Icc_subset_Icc le_rfl a1.le)) (l.trans z.symm)
    (fun _ h => d _ ⟨h.1,h.2.trans a1⟩)
  obtain ⟨j,⟨aj,jb⟩,u₂⟩ := between d ha ab hb z w
  have cl {p q r : ℝ} (hp : 0 < p) (pq : p < q) (qr : q < r) (hr : r < 1)
      (P : g p=0) (Q : g q=0) (R : g r=0) : False := by
    obtain ⟨y,⟨py,yq⟩,h⟩ := between d₁ hp pq (qr.trans hr) P Q
    obtain ⟨t,⟨qt,tr⟩,k⟩ := between d₁ (hp.trans pq) qr hr Q R
    obtain ⟨x,⟨yx,xt⟩,e⟩ := between d₂ (hp.trans py) (yq.trans qt) (tr.trans hr) h k
    exact (pos _ ⟨(hp.trans py).trans yx,xt.trans (tr.trans hr)⟩).ne' e
  exact s.elim (fun h => cl i0 ia aj (jb.trans hb) u₁ h u₂)
    (fun h => cl i0 (ia.trans aj) jb hb u₁ u₂ h)

theorem diagonal {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : deficit x x ≤ Q x := by
  rcases hx.1.eq_or_lt with a|a
  · simp [← a,deficit,Q]
  rcases hx.2.eq_or_lt with b|b
  · rw [b]; simpa [deficit,Q] using (add_pos posB posA).le
  have ht : Q (1/2) = κ := by unfold Q A B κ; ring
  by_cases e : x = 1/2
  · rw [e,at_half.1,ht]
  by_contra! bad
  let coeff := (Q x-deficit x x)/(x*(x-1/2)^2)
  have neg : coeff < 0 := div_neg_of_neg_of_pos (sub_neg.mpr bad)
    (mul_pos a (sq_pos_of_ne_zero (sub_ne_zero.mpr e)))
  let F (z : ℝ) := Q z-SignalChain.diagonal z-coeff*(z*(z-1/2)^2)
  let G (z : ℝ) := B+2*A*z-d₁ z-coeff*(3*z^2-2*z+1/4)
  let U (z : ℝ) := 2*A-d₂ z-coeff*(6*z-2)
  let V (z : ℝ) := -d₃ z-6*coeff
  have l : F 0=0 := by simp [F,Q,SignalChain.diagonal,deficit]
  have t : F (1/2)=0 := by
    unfold F SignalChain.diagonal
    rw [ht,at_half.1]; ring
  have j : G (1/2)=0 := by unfold G; rw [at_half.2]; ring
  have k : F x=0 := by
    unfold F SignalChain.diagonal coeff
    rw [div_mul_cancel₀ _ (mul_pos a (sq_pos_of_ne_zero (sub_ne_zero.mpr e))).ne',sub_self]
  have c : ContinuousOn F (Icc 0 1) := by
    unfold F Q SignalChain.diagonal deficit
    fun_prop
  have first : Step F G := by
    intro z hz
    have X := hasDerivAt_id' z
    convert ((X.fun_mul ((X.const_mul A).const_add B)).sub (first_step _ hz)).sub
      ((X.fun_mul ((X.sub_const (1/2)).fun_pow 2)).const_mul coeff) using 1
    · rfl
    unfold G; ring
  have second : Step G U := by
    intro z hz
    have X := hasDerivAt_id' z
    convert (((X.const_mul (2*A)).const_add B).sub (next_steps.1 _ hz)).sub
      (((((X.fun_pow 2).const_mul 3).sub (X.const_mul 2)).add_const (1/4)).const_mul coeff) using 1
    unfold U; ring
  have third : Step U V := by
    intro z hz
    have X := hasDerivAt_id' z
    convert ((next_steps.2.1 _ hz).const_sub (2*A)).sub
      (((X.const_mul 6).sub_const 2).const_mul coeff) using 1
    unfold V; ring
  have pos (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : 0 < V z := by
    have n := hz.1
    have m := sub_pos.mpr hz.2
    unfold V d₃
    rw [neg_div]
    linarith only [neg,show 0 < 2/(1+z)^2 by positivity,
      show 0 < 2/(1+z) by positivity,show 0 < 2/(1-z) by positivity]
  rcases lt_or_gt_of_ne e with h|h
  · exact ordered first second third c l pos a h (by norm_num) k t (Or.inr j)
  · exact ordered first second third c l pos (by norm_num) h b t k (Or.inl j)


variable {x y : ℝ}

theorem pairwise (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*binEntropy y+y*binEntropy x ≤ binEntropy (x*y)+
      (B/2*(x+y)+A*(x*y)) := by
  apply sub_le_iff_le_add'.mp
  apply (SignalGram.comparison hx hy).trans
  rw [← sqrt_mul (SignalGram.diagonal hx)]
  have u := mul_le_mul (diagonal hx) (diagonal hy) (SignalGram.diagonal hy)
    ((SignalGram.diagonal hx).trans (diagonal hx))
  have p := posB
  have q := posA
  have X := hx.1
  have Y := hy.1
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,u.trans ?_⟩
  unfold Q
  linarith only [sq_nonneg (B*(x-y))]

lemma simple (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*binEntropy y ≤ binEntropy (x*y) := by
  have t := strictConcave_binEntropy.concaveOn.2 hy
    (show 0 ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) hx.1
    (sub_nonneg.mpr hx.2) (by ring)
  simpa only [smul_eq_mul,mul_zero,add_zero,binEntropy_zero] using t

def cap (q : ℝ) := (1-q)*(B+A*q)

lemma cap_id (q : ℝ) : cap q = κ-B*(q-1/2)-A*(q-1/2)^2 := by
  unfold cap κ B A
  ring

lemma cap_mono {q r : ℝ} (h : 1/2 ≤ q) (t : q ≤ r) : cap r ≤ cap q := by
  rw [cap_id,cap_id]
  have a := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right t (1/2)) 2
  linarith only [mul_le_mul_of_nonneg_left a posA.le,
    mul_le_mul_of_nonneg_left t posB.le]

lemma combine {q e u : ℝ} (hq : q ∈ Icc (1/2:ℝ) 1) (a : q*e ≤ u)
    (b : 2*q*e ≤ u + (B*q+A*q^2)) : e-u ≤ cap q := by
  apply le_of_mul_le_mul_left _ (show 0 < q by linarith [hq.1])
  unfold cap
  linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hq.2),
    mul_le_mul_of_nonneg_left a (show 0 ≤ 2*q-1 by linarith only [hq.1])]

open SignalMean

theorem mean {I : Type} [Fintype I] {w z : I → ℝ} (hw : Law w)
    (hz : ∀ i, z i ∈ Icc (0:ℝ) 1) (m : 1/2 ≤ E w z) :
    E w (bitH z) - pair w (iidH z) ≤ cap (E w z) := by
  have hi : E w z ≤ 1 := (mono hw (g:=fun _ => 1) (fun i => (hz i).2)).trans_eq (const hw 1)
  apply combine ⟨m,hi⟩
  · have t : pair w (fun i j => z i*bitH z j) ≤ pair w (iidH z) :=
      pair_mono hw (fun i j => simple (hz i) (hz j))
    rwa [SignalMean.pair_mul] at t
  · have u : pair w (fun i j => z i*bitH z j+bitH z i*z j) ≤
        pair w (fun i j => iidH z i j + (B/2*(z i+z j)+A*(z i*z j))) := by
      apply pair_mono hw
      intro i j
      rw [mul_comm (bitH z i)]
      exact pairwise (hz i) (hz j)
    rw [SignalMean.pair_add,SignalMean.pair_mul,SignalMean.pair_mul,
      SignalMean.pair_add,SignalMean.pair_add,pair_const,pair_const,SignalMean.pair_mul] at u
    have v : pair w (fun i j => z i+z j) = E w z+E w z := by
      unfold pair
      simp only [SignalMean.add,SignalMean.const hw]
    rw [v] at u
    linarith only [u]

end Frankl.CommonParabola
