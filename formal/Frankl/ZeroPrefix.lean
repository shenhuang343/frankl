module

public import Frankl.PrefixReserve

/-!
# A large-distance pair and a charge on prefixes

The numerical log bounds in extreme_gain are checked separately.
The input marginals are both p. Ties and degenerate cells are allowed.
-/
@[expose] public section
noncomputable section
namespace Frankl.ZeroPrefix
open PrefixReserve Real

def four (a b c d : ℝ) := negMulLog a + negMulLog b + negMulLog c + negMulLog d

lemma group_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog a + negMulLog b =
    negMulLog (a+b) + (a+b)*binEntropy (a/(a+b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have e : a=0 := by linarith
    have f : b=0 := by linarith
    simp [e,f]
  have e := negMulLog_mul (a+b) (a/(a+b))
  have f := negMulLog_mul (a+b) (1-a/(a+b))
  rw [mul_div_cancel₀ _ h.ne'] at e
  rw [mul_sub,mul_one,mul_div_cancel₀ _ h.ne',add_sub_cancel_left] at f
  rw [e,f,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

lemma pair_upper {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : a+b+c+d = 1) :
    four a b c d ≤ binEntropy (a+d)+log 2 := by
  have e := group_two ha hd
  have f := group_two hb hc
  have g := mul_le_mul_of_nonneg_left (binEntropy_le_log_two (p:=a/(a+d))) (add_nonneg ha hd)
  have k := mul_le_mul_of_nonneg_left (binEntropy_le_log_two (p:=b/(b+c))) (add_nonneg hb hc)
  unfold four
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,show 1-(a+d) = b+c by linarith only [he]]
  linarith only [e,f,g,k,congrArg (fun t => t*log 2) he]

lemma pair_lower {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d)
    (he : a+b+b+d = 1) :
    binEntropy (2*b)+(2*b)*log 2 ≤ four a b b d := by
  have e := group_two ha hd
  have f := group_two hb.le hb.le
  rw [show b/(b+b) = 2⁻¹ by field_simp; ring, binEntropy_two_inv] at f
  have h : a/(a+d) ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right hd) (add_nonneg ha hd)
  have g := mul_nonneg (add_nonneg ha hd)
    (binEntropy_nonneg (div_nonneg ha (add_nonneg ha hd)) h)
  unfold four
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, two_mul,
      show 1-(b+b) = a+d by linarith only [he]]
  linarith only [e,f,g]

lemma output_range {q D : ℝ} (hl : 1/2 ≤ q) (hu : q ≤ 524/1000)
    (hd : 465/1000 ≤ D) (h : D ≤ 1/2) :
    490/1000 ≤ 2*(q^2-(q-D)^2) ∧ 2*(q^2-(q-D)^2) ≤ 550/1000 := by
  have hj := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ D by linarith)
  have hh := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1-D-465/1000 by linarith)
  have ht := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 524/1000+q by linarith)
  constructor
  · linarith only [hj,hh]
  · linarith only [ht,sq_nonneg (q-D)]

lemma entropy_gain {q D l : ℝ} (hl : 1/2 ≤ q) (hu : q ≤ 524/1000)
    (hd : 465/1000 ≤ D) (h : D ≤ 1-q) (hn : 0 ≤ l) (hm : l ≤ 848/1000)
    (hi : binEntropy (70/1000)+log 2 ≤ 948/1000)
    (ho : 688/1000 ≤ binEntropy (550/1000)) (ht : 693/1000 ≤ log 2) :
    let y := q^2-(q-D)^2
    875/10000 <
      four ((q-D)^2) y y (1-2*q^2+(q-D)^2) - l*four (q-D) D D (1-q-D) := by
  let y := q^2-(q-D)^2
  have h₁ : D ≤ 1/2 := by linarith
  have h₂ : 0 ≤ D := by linarith
  have h₃ : 0 ≤ q-D := by linarith
  have h₄ : 0 ≤ 1-q-D := by linarith
  have he := pair_upper h₃ h₂ h₂ h₄ (by ring)
  have hi' := binEntropy_strictMonoOn.monotoneOn
    (show (q-D)+(1-q-D) ∈ Set.Icc (0:ℝ) 2⁻¹ from ⟨by linarith,by linarith⟩)
    (show (70/1000:ℝ) ∈ Set.Icc 0 2⁻¹ by constructor <;> norm_num) (by linarith)
  have hI := mul_le_mul_of_nonneg_left (he.trans (show _ ≤ 948/1000 by linarith only [hi',hi])) hn
  obtain ⟨hx,hz⟩ : 490/1000 ≤ 2*y ∧ 2*y ≤ 550/1000 := output_range hl hu hd h₁
  have hy : 0 < y := by linarith
  have hh : 0 ≤ 1-2*q^2+(q-D)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 524/1000+q by linarith),sq_nonneg (q-D)]
  have hs := pair_lower (sq_nonneg (q-D)) hy hh (by unfold y; ring)
  have hb : binEntropy (550/1000) ≤ binEntropy (2*y) := by
    rcases le_total (2*y) (1/2) with l'|l'
    · rw [← binEntropy_one_sub (2*y)]
      exact binEntropy_strictAntiOn.antitoneOn ⟨by linarith,by linarith⟩
        ⟨by norm_num,by norm_num⟩ (by linarith)
    exact binEntropy_strictAntiOn.antitoneOn ⟨by linarith,by linarith⟩
        ⟨by norm_num,by norm_num⟩ hz
  have hL := mul_le_mul hx ht (by norm_num) (by linarith)
  change _ < four _ y y _ - _
  linarith only [hs,hb,hL,ho,hI,hm]

theorem extreme_gain {q D l B μ : ℝ} (hl : 1/2 ≤ q) (hu : q ≤ 524/1000)
    (hd : 465/1000 ≤ D) (h : D ≤ 1-q) (hn : 0 ≤ l) (hm : l ≤ 848/1000)
    (hc : B ≤ 10) (hμ : 0 ≤ μ) (hu' : μ ≤ 1/4)
    (hi : binEntropy (70/1000)+log 2 ≤ 948/1000)
    (ho : 688/1000 ≤ binEntropy (550/1000)) (ht : 693/1000 ≤ log 2) :
    let y := q^2-(q-D)^2
    B*μ*(D-465/1000) ≤
      four ((q-D)^2) y y (1-2*q^2+(q-D)^2) - l*four (q-D) D D (1-q-D) := by
  apply le_trans _ (entropy_gain hl hu hd h hn hm hi ho ht).le
  calc
    _ ≤ 10*(1/4)*(1/2-465/1000:ℝ) :=
      mul_le_mul (mul_le_mul hc hu' hμ (by norm_num)) (by linarith)
        (sub_nonneg.mpr hd) (by norm_num)
    _ = _ := by norm_num

lemma diameter_price {B μ D e g : ℝ} (hB : 0 ≤ B)
    (ht : e ≤ D*μ) (hg : B*μ*(D-465/1000) ≤ g) :
    -B*(465/1000)*μ ≤ g-B*e := by
  linarith only [hg,mul_le_mul_of_nonneg_left ht hB]

def debit (d t x c z v : ℝ) := penalty d t x + if v ≤ z then c else 0

lemma debit_nonneg {c : ℝ} (d t x z v : ℝ) (hc : 0 ≤ c) :
    0 ≤ debit d t x c z v :=
  add_nonneg (le_max_left _ _) (by split <;> linarith)

lemma tangent {d t h x u v z l c f q r : ℝ} (hd : 0 ≤ d) (hl : d ≤ l)
    (hx : x ≤ h+u) (hv : v ≤ u) (hc : 0 ≤ c) (hf : f ≤ q) :
    z-l*(h+u)-debit d t (h+v) c q r ≤ z-l*x-debit d t x c f r := by
  have k : (if r ≤ f then c else 0) ≤ if r ≤ q then c else 0 := by
    split_ifs <;> linarith
  unfold debit
  linarith only [PrefixReserve.tangent (z:=z) (t:=t) hd hl hx hv,k]

/-- The same prefix works for either choice of the entropy coefficient. -/
lemma adjusted {d t x c z v M a : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ a)
    (hd : a ≤ M*d) :
    a*(t-x)+(if v ≤ z then M*c else 0) ≤ M*debit d t x c z v := by
  have k := cover (t:=t) (x:=x) hm ha hd
  unfold debit
  split <;> linarith

/-- The shorter suffix pays the discounted target. When the charge
vanishes, the longer suffix or the all-zero estimate must suffice. -/
theorem alternative {d t x c z v M a S H T : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ a)
    (hd : a ≤ M*d)
    (small : z < v → T < S ∨ T < S+a*(H-x)-a*(H-t))
    (large : v ≤ z → T-M*c < S ∨ T-M*c < S+a*(H-x)-a*(H-t)) :
    T < S+M*debit d t x c z v := by
  have h := adjusted (t:=t) (x:=x) (c:=c) (z:=z) (v:=v) hm ha hd
  have h₀ := adjusted (a:=0) (t:=t) (x:=x) (c:=c) (z:=z) (v:=v) hm le_rfl (ha.trans hd)
  rcases le_or_gt v z with u|u
  · rw [ite_eq_left u] at h h₀
    rcases large u with l|l <;> linarith
  · rw [ite_eq_right u.not_ge] at h h₀
    rcases small u with l|l <;> linarith

end Frankl.ZeroPrefix
