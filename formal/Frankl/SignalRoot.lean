module
public import Frankl.SignalDiagonal

/-!
# Rational enclosures for the stationary equation

Each logarithm is bounded using Mathlib's power series with an explicit
upper tail. The largest expansion uses 23 terms.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalRoot
open Real Set SignalChain SignalGram SignalFifth

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private lemma two :
    0.693147180559945309417 ≤ log (2) ∧ log (2) ≤ 0.693147180559945309418 := by
  have a := sum_range_le_log_div (x := (1 / 3:ℝ)) (by norm_num) (by norm_num) 23
  have b := log_div_le_sum_range_add (x := (1 / 3:ℝ)) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at a b ⊢
  constructor <;> linarith only [a,b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private lemma leftA :
    0.167881672318002329817 ≤ log (2/(1+0.690907738725407754)) ∧ log (2/(1+0.690907738725407754)) ≤ 0.167881672318002329818 := by
  have a := sum_range_le_log_div (x := (154546130637296123 / 1845453869362703877:ℝ)) (by norm_num) (by norm_num) 11
  have b := log_div_le_sum_range_add (x := (154546130637296123 / 1845453869362703877:ℝ)) (by norm_num) (by norm_num) 11
  norm_num [Finset.sum_range_succ] at a b ⊢
  constructor <;> linarith only [a,b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private lemma leftB :
    0.212178894645982846154 ≤ log (4*(1-0.690907738725407754)) ∧ log (4*(1-0.690907738725407754)) ≤ 0.212178894645982846155 := by
  have a := sum_range_le_log_div (x := (29546130637296123 / 279546130637296123:ℝ)) (by norm_num) (by norm_num) 11
  have b := log_div_le_sum_range_add (x := (29546130637296123 / 279546130637296123:ℝ)) (by norm_num) (by norm_num) 11
  norm_num [Finset.sum_range_succ] at a b ⊢
  constructor <;> linarith only [a,b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private lemma rightA :
    0.167881672318002329225 ≤ log (2/(1+0.690907738725407755)) ∧ log (2/(1+0.690907738725407755)) ≤ 0.167881672318002329226 := by
  have a := sum_range_le_log_div (x := (61818452254918449 / 738181547745081551:ℝ)) (by norm_num) (by norm_num) 11
  have b := log_div_le_sum_range_add (x := (61818452254918449 / 738181547745081551:ℝ)) (by norm_num) (by norm_num) 11
  norm_num [Finset.sum_range_succ] at a b ⊢
  constructor <;> linarith only [a,b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private lemma rightB :
    0.212178894645982842919 ≤ log (4*(1-0.690907738725407755)) ∧ log (4*(1-0.690907738725407755)) ≤ 0.212178894645982842920 := by
  have a := sum_range_le_log_div (x := (11818452254918449 / 111818452254918449:ℝ)) (by norm_num) (by norm_num) 11
  have b := log_div_le_sum_range_add (x := (11818452254918449 / 111818452254918449:ℝ)) (by norm_num) (by norm_num) 11
  norm_num [Finset.sum_range_succ] at a b ⊢
  constructor <;> linarith only [a,b]


def lo : ℝ := 0.690907738725407754
def hi : ℝ := 0.690907738725407755

theorem bracket : 0 < d₁ lo ∧ d₁ hi < 0 ∧
    0.525265508241942979599 ≤ log (1+lo) ∧
    log (1+hi) ≤ 0.525265508241942980193 := by
  have a := leftA
  have b := leftB
  have c := rightA
  have e := rightB
  have four : log 4 = 2*log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num),two_mul]
  rw [log_div (by norm_num) (by norm_num)] at a c
  rw [log_mul (by norm_num) (by norm_num),four] at b e
  unfold d₁ hi lo
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,e,two]

structure Parameters (t k d : ℝ) : Prop where
  root : t ∈ Icc lo hi
  coeff : k ∈ Ico (0:ℝ) (1/2)
  bounds : d ∈ Icc (0.234229480066404406:ℝ) 0.234229480066404408
  half : g k t = 1/2
  value : deficit t t = d*log 2
  critical : d₁ t = 0

lemma interior {t : ℝ} (ht : t ∈ Icc lo hi) : t ∈ Ioo (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num [lo]) ht.1,lt_of_le_of_lt ht.2 (by norm_num [hi])⟩

lemma stationary : ∃ t ∈ Icc lo hi, d₁ t = 0 := by
  have c : ContinuousOn d₁ (Icc lo hi) := by
    intro t ht
    exact (next_steps.1 _ (interior ht)).continuousAt.continuousWithinAt
  exact intermediate_value_Icc' (show lo ≤ hi by norm_num [lo,hi]) c
    (show 0 ∈ Icc (d₁ hi) (d₁ lo) from ⟨bracket.2.1.le, bracket.1.le⟩)

lemma parameter_k {t : ℝ} (ht : t ∈ Icc lo hi) :
    ∃ k ∈ Ico (0:ℝ) (1/2), g k t = 1/2 := by
  have h := (interior ht).1
  have a := sub_pos.mpr (interior ht).2
  have t1 : 6909/10000 ≤ t := le_trans (by norm_num [lo]) ht.1
  have t2 : t ≤ 691/1000 := le_trans ht.2 (by norm_num [hi])
  have t3 : (6909/10000:ℝ)^2 ≤ t^2 := by gcongr
  have t4 : t^2 ≤ (691/1000:ℝ)^2 := by gcongr
  have t5 : (309/1000:ℝ)^2 ≤ (1-t)^2 := by gcongr; linarith
  refine ⟨(1/2-t^2)/(t^2*(1-t)^2),⟨div_nonneg (by linarith only [t4]) (by positivity),
    (div_lt_iff₀ (by positivity)).mpr ?_⟩, ?_⟩
  · linarith only [t3,mul_le_mul t3 t5 (by positivity) (by positivity)]
  · unfold g; field_simp; ring

lemma parameter_d {t : ℝ} (ht : t ∈ Icc lo hi) (hs : d₁ t = 0) :
    ∃ d ∈ Icc (0.234229480066404406:ℝ) 0.234229480066404408, deficit t t = d*log 2 := by
  have l := (bracket.2.2.1.trans (log_le_log
    (show 0 < 1+lo by norm_num [lo]) (add_le_add_right ht.1 1)))
  have h := ((log_le_log (show 0 < 1+t by linarith [(interior ht).1])
    (add_le_add_right ht.2 1)).trans bracket.2.2.2)
  have a : deficit t t = (1-t)*log (1+t) := by
    change SignalChain.diagonal t = _
    rw [diagonal_formula (interior ht)]
    unfold d₁ at hs
    linarith only [congrArg (fun z => (1-t)*z) hs]
  have A : 1-hi ≤ 1-t := sub_le_sub_left ht.2 _
  have B : 1-t ≤ 1-lo := sub_le_sub_left ht.1 _
  have C := mul_le_mul A l (by norm_num) (sub_pos.mpr (interior ht).2).le
  have D := mul_le_mul B h (by linarith only [l]) (by norm_num [lo])
  have p := log_pos (show (1:ℝ)<2 by norm_num)
  unfold hi at C
  unfold lo at D
  refine ⟨deficit t t/log 2,⟨(le_div_iff₀ p).mpr ?_, (div_le_iff₀ p).mpr ?_⟩,
    (div_mul_cancel₀ _ p.ne').symm⟩ <;> linarith only [a,C,D,two]

theorem exist : ∃ t k d : ℝ, Parameters t k d := by
  obtain ⟨t,ht,h⟩ := stationary
  obtain ⟨k,hk,g⟩ := parameter_k ht
  obtain ⟨d,hd,f⟩ := parameter_d ht h
  exact ⟨t,k,d,ht,hk,hd,g,f,h⟩

variable {t k d : ℝ}

lemma Parameters.min_d (p : Parameters t k d) : 23/100 ≤ d :=
  le_trans (by norm_num) p.bounds.1

theorem Parameters.majorant (p : Parameters t k d) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    deficit x x ≤ d*binEntropy (g k x) :=
  SignalDiagonal.estimate (interior p.root) p.coeff p.min_d p.half p.value p.critical hx

theorem Parameters.unique (p : Parameters t k d) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hxt : x ≠ t) : deficit x x < deficit t t :=
  SignalDiagonal.peak (interior p.root) p.coeff p.min_d p.half p.value p.critical hx hxt

theorem Parameters.digits (p : Parameters t k d) :
    (1-d)/2 ∈ Ioo (0.38288525996679779:ℝ) 0.38288525996679780 ∧
    2/(1+d) ∈ Ioo (1.62044419802093477:ℝ) 1.62044419802093479 ∧
    1/(4-2/(1+d)) ∈ Ioo (0.42024650111937058:ℝ) 0.42024650111937059 := by
  have h := p.bounds
  have a : 0 < 1+d := by linarith [h.1]
  have b : 2/(1+d) ∈ Ioo (1.62044419802093477:ℝ) 1.62044419802093479 :=
    ⟨(lt_div_iff₀ a).mpr (by linarith [h.2]), (div_lt_iff₀ a).mpr (by linarith [h.1])⟩
  have c : 0 < 4-2/(1+d) := by linarith [b.2]
  exact ⟨⟨by linarith [h.2],by linarith [h.1]⟩,b,
    ⟨(lt_div_iff₀ c).mpr (by linarith [b.1]),(div_lt_iff₀ c).mpr (by linarith [b.2])⟩⟩

end Frankl.SignalRoot
