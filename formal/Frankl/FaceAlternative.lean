module

public import Frankl.SingleTests

/-!
# A uniform negative test for each point when common weights fail
-/

@[expose] public section
namespace Frankl.SingleFace
open Finset LocalWeights StopEvents Classes

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {t d : ℝ}

noncomputable def shift (q : α → ℝ) (i : α) (d : ℝ) :=
  fun j => (q j+(if i=j then d else 0))/(1+d)

lemma valid_shift (u : q ∈ simplex V) (hi : i ∈ V) (p : 0 < d) :
    shift q i d ∈ simplex V := by
  have e : (0:ℝ) < 1+d := by positivity
  have m : ∀ j, 0 ≤ q j := u.1.1
  have b : ∀ j, q j ≤ 1 := u.1.2
  have v : ∑ j ∈ V, q j = 1 := u.2
  refine ⟨⟨fun j => ?_,fun j => ?_⟩,?_⟩
  · apply div_nonneg _ e.le
    exact add_nonneg (m j) (by split <;> positivity)
  · apply (div_le_iff₀ e).mpr
    change q j+(if i=j then d else 0) ≤ 1*(1+d)
    split <;> linarith only [b j,p]
  change ∑ j ∈ V, shift q i d j = 1
  unfold shift
  rw [← sum_div,sum_add_distrib,v]
  simp [hi,div_self e.ne']

lemma score_shift (hi : i ∈ V) (H : CubeFamily α) :
    score V (shift q i d) H = (score V q H + d*mark i H)/(1+d) := by
  simp only [score,shift,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib]
  simp [ite_mul,hi]

lemma uniform (u : q ∈ simplex V) (s : t < 0) (hi : i ∈ V)
    (a : ∀ H ∈ tests V P, t ≤ score V q H)
    (h : ∀ w ∈ simplex V, ∃ H ∈ tests V P, score V w H ≤ t) :
    ∃ H, Simple V P i H ∧ score V q H ≤ t/2 := by
  let d := -t/(2*2^#V)
  have f : 0 < d := by unfold d;exact div_pos (neg_pos.mpr s) (by positivity)
  have e : d*2^#V = -t/2 := by unfold d;field_simp
  obtain ⟨H,m,b⟩ := h _ (valid_shift u hi f)
  rw [score_shift hi,div_le_iff₀ (by positivity)] at b
  have g := a _ m
  obtain ⟨j,_,z⟩ := mem_tests.mp m
  have y := mul_neg_of_pos_of_neg f s
  have l : i = j := by
    by_contra r
    linarith only [b,g,y,mul_nonneg f.le (z.others hi r)]
  subst j
  have v := mul_le_mul_of_nonneg_left (mark_min z.fit i) f.le
  exact ⟨H,z,by linarith only [b,v,e,y]⟩

def Certificate (V : Finset α) (P : CubeFamily α) : Prop :=
  ∃ q ∈ simplex V, FaceTest V P q

theorem alternative (p : P ⊆ V.powerset) (v : V.Nonempty) (fail : ¬Certificate V P) :
    ∃ q ∈ simplex V, ∃ d : ℝ, 0 < d ∧
      ∀ i ∈ V, ∃ H, Simple V P i H ∧ score V q H ≤ -d := by
  obtain ⟨w,u,t,a,h⟩ := best p v
  have e : t < 0 := by
    by_contra! k
    exact fail ⟨w,u,necessary p (lower_iff.mpr fun H r => k.trans (a H r))⟩
  refine ⟨w,u,-(t/2),by linarith only [e],fun i hi => ?_⟩
  rw [neg_neg]
  exact uniform u e hi a h

end Frankl.SingleFace
