module
public import Frankl.SignalChain

/-!
# Attaining the stationary diagonal bound
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalDiagonal
open Real Set SignalGram SignalChain SignalFifth SignalRolle

def gap (k d x : ℝ) := d*H k x - SignalChain.diagonal x
def slope (k d x : ℝ) := d*h₁ k x - d₁ x

lemma cont (k d : ℝ) : Continuous (gap k d) := by
  unfold gap H g SignalChain.diagonal deficit
  fun_prop

lemma cont_slope {k : ℝ} (hk : k ∈ Ico (0:ℝ) (1/2)) (d : ℝ) :
    ContinuousOn (slope k d) (Ico 0 1) := by
  have T : ContinuousOn d₁ (Ico 0 1) := by
    have A : ContinuousOn (fun x : ℝ => log (1+x)) (Ico 0 1) :=
      (continuous_const.add continuous_id).continuousOn.log
        (fun x h => by change 1+x ≠ 0; linarith [h.1])
    have B : Continuous (fun x : ℝ => (1-x)*log (1-x)) :=
      continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact continuous_const.continuousOn.mul ((continuous_id.continuousOn.mul A).add
      B.continuousOn)
  exact (continuous_const.continuousOn.mul (first_cont hk)).sub T

lemma origin (k d : ℝ) : gap k d 0 = 0 ∧ gap k d 1 = 0 ∧ slope k d 0 = 0 := by
  simp [gap,slope,SignalChain.diagonal,deficit,H,h₁,d₁,g,p]

private lemma combine {u v u' v' : ℝ → ℝ} (d : ℝ) (A : Step u u') (B : Step v v') :
    Step (fun x => d*u x-v x) (fun x => d*u' x-v' x) :=
  fun x hx => ((A x hx).const_mul d).fun_sub (B x hx)

theorem strict {t k d x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k ∈ Ico (0:ℝ) (1/2))
    (hd : 23/100 ≤ d) (hg : g k t = 1/2) (hm : deficit t t = d*log 2)
    (hs : d₁ t = 0) (hx : x ∈ Ioo (0:ℝ) 1) (hxt : x ≠ t) :
    deficit x x < d*binEntropy (g k x) := by
  have m : gap k d t = 0 := by
    unfold gap H SignalChain.diagonal
    rw [hg,one_div,binEntropy_two_inv,hm,sub_self]
  have v : slope k d t = 0 := by
    unfold slope h₁ b₁
    rw [hs,hg,show (1:ℝ)-1/2=1/2 by norm_num]
    ring
  obtain ⟨a,b,c,e,j⟩ := chain hk
  obtain ⟨u₁,u₂,u₃,u₄⟩ := next_steps
  obtain ⟨f0,f1,s0⟩ := origin k d
  have key := hermite (combine d a first_step) (combine d b u₁) (combine d c u₂)
    (combine d e u₃) (combine d j u₄) (cont k d).continuousOn (cont_slope hk d)
    f0 f1 s0 ht m v (fun _ h => fifth_neg h hk hd) hx hxt
  exact sub_pos.mp key

theorem estimate {t k d x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k ∈ Ico (0:ℝ) (1/2))
    (hd : 23/100 ≤ d) (hg : g k t = 1/2) (hm : deficit t t = d*log 2)
    (hs : d₁ t = 0) (hx : x ∈ Icc (0:ℝ) 1) : deficit x x ≤ d*binEntropy (g k x) := by
  rcases hx.1.eq_or_lt with h|h
  · simp [← h,deficit,g]
  rcases hx.2.eq_or_lt with b|b
  · simp [b,deficit,g]
  by_cases z : x = t
  · rw [z,hg,one_div,binEntropy_two_inv,hm]
  exact (strict ht hk hd hg hm hs ⟨h,b⟩ z).le

theorem peak {t k d x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hk : k ∈ Ico (0:ℝ) (1/2))
    (hd : 23/100 ≤ d) (hg : g k t = 1/2) (hm : deficit t t = d*log 2)
    (hs : d₁ t = 0) (hx : x ∈ Icc (0:ℝ) 1) (hxt : x ≠ t) : deficit x x < deficit t t := by
  have a : 0 < d := by linarith
  have b : 0 < log 2 := log_pos (by norm_num)
  rw [hm]
  rcases hx.1.eq_or_lt with h|h
  · simpa [← h,deficit] using mul_pos a b
  rcases hx.2.eq_or_lt with u|u
  · simpa [u,deficit] using mul_pos a b
  exact (strict ht hk hd hg hm hs ⟨h,u⟩ hxt).trans_le
    (mul_le_mul_of_nonneg_left binEntropy_le_log_two a.le)

end Frankl.SignalDiagonal
