module

public import Frankl.FourthReplacement

/-!
# Weights with the largest direction distinguished
-/

@[expose] public section
namespace Frankl.QuarterFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {g q f u L B μ : α → ℝ} {h d e s m l N t a b r x T W J : ℝ}

noncomputable def dot (V : Finset α) (g f : α → ℝ) : ℝ := ∑ i ∈ V, g i * f i

structure Peak (V : Finset α) (j : α) (g : α → ℝ) (d e s : ℝ) : Prop where
  size : 6 ≤ #V
  here : j ∈ V
  head : g j = d
  nonneg : 0 ≤ e
  pos : ∀ i ∈ V, 0 ≤ g i
  rest : ∀ i ∈ V.erase j, g i ≤ e
  full : ∑ i ∈ V, g i = s

noncomputable def adjust (g : α → ℝ) (j : α) (e : ℝ) (i : α) :=
  if i = j then e else g i

lemma Peak.rest_weight (p : Peak V j g d e s) : Weights (V.erase j) g (s-d) e := by
  refine ⟨fun _ x => p.pos _ (mem_of_mem_erase x),p.rest,?_⟩
  rw [← p.full,← p.head,← sum_erase_add _ _ p.here,add_sub_cancel_right]

lemma Peak.adjust_weight (p : Peak V j g d e s) :
    Weights V (adjust g j e) (s-d+e) e := by
  refine ⟨?_,?_,?_⟩
  · intro i x
    by_cases z : i = j <;> simp [adjust,z,p.nonneg,p.pos i x]
  · intro i x
    by_cases z : i = j
    · simp [adjust,z]
    exact (ite_eq_right z).le.trans (p.rest _ (mem_erase.mpr ⟨z,x⟩))
  rw [← sum_erase_add _ _ p.here,← p.rest_weight.total]
  congr 1
  · exact sum_congr rfl (fun _ x => ite_eq_right (mem_erase.mp x).1)
  simp [adjust]

lemma Peak.adjust_dot (p : Peak V j g d e s) (f : α → ℝ) :
    dot V g f = (d-e)*f j + dot V (adjust g j e) f := by
  have v : (∑ i ∈ V.erase j, adjust g j e i * f i) = ∑ i ∈ V.erase j, g i * f i :=
    sum_congr rfl fun i x => by rw [adjust,ite_eq_right (mem_erase.mp x).1]
  unfold dot
  rw [← sum_erase_add _ _ p.here,← sum_erase_add V (fun i => adjust g j e i * f i) p.here,
    v,p.head,adjust,ite_eq_left rfl]
  ring

lemma Peak.shift_dot (p : Peak V j g d e s) (f : α → ℝ) (b : ℝ) :
    dot V g f = d*f j + (s-d)*b + dot (V.erase j) g (fun i => f i - b) := by
  unfold dot
  rw [← sum_erase_add _ _ p.here,p.head]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,p.rest_weight.total]
  ring

lemma bounded_excess (w : Weights V g s e) (n : 0 ≤ e)
    (v : ∀ S ⊆ V, ∑ i ∈ S, (u i-l) ≤ m-l) :
    dot V g u ≤ s*l+e*(m-l) := by
  let S := V.filter fun i => l ≤ u i
  have z : S ⊆ V := filter_subset ..
  have a : ∑ i ∈ S, g i * (u i-l) ≤ e * (∑ i ∈ S, (u i-l)) := by
    rw [mul_sum]
    exact sum_le_sum (fun _ x => mul_le_mul_of_nonneg_right (w.cap _ (z x))
      (sub_nonneg.mpr (mem_filter.mp x).2))
  have b : ∑ i ∈ V \ S, g i * (u i-l) ≤ 0 := by
    apply sum_nonpos
    intro i x
    obtain ⟨y,t⟩ := mem_sdiff.mp x
    exact mul_nonpos_of_nonneg_of_nonpos (w.pos _ y)
      (sub_nonpos.mpr (le_of_not_ge (fun e => t (mem_filter.mpr ⟨y,e⟩))))
  have c := sum_sdiff z (f:=fun i => g i * (u i-l))
  conv_rhs at c => simp only [mul_sub,sum_sub_distrib,← sum_mul,w.total]
  unfold dot
  linarith only [a,b,c,mul_le_mul_of_nonneg_left (v S z) n]

theorem Peak.excess (p : Peak V j g d e s)
    (v : ∀ S ⊆ V, ∑ i ∈ S, (u i-l) ≤ m-l) :
    dot V g u ≤ (d-e)*u j+(s-d)*l+e*m := by
  rw [p.adjust_dot]
  linarith only [bounded_excess p.adjust_weight p.nonneg v]



lemma Peak.pair (p : Peak V j g d e s) (sq₀ : ∑ i ∈ V, (g i)^2 = T)
    (v : ∀ i ∈ V.erase j, 2*u j + u i ≤ 3/4-d-g i/2+3*l/2) :
    dot V g u ≤ d*u j+(s-d)*(3/4-d-2*u j+3*l/2)-(T-d*d)/2 := by
  let t := 3/4-d-2*u j+3*l/2
  have a : dot (V.erase j) g (fun i => u i - t) ≤ ∑ i ∈ V.erase j, -((g i)^2)/2 := by
    refine sum_le_sum fun i x => ?_
    dsimp only
    have b : u i - t ≤ -(g i)/2 := by unfold t; linarith only [v i x]
    linarith only [mul_le_mul_of_nonneg_left b (p.pos _ (mem_of_mem_erase x))]
  rw [← sum_div,sum_neg_distrib] at a
  rw [← sum_erase_add _ _ p.here,p.head] at sq₀
  rw [p.shift_dot u t]
  change _ ≤ d*u j+(s-d)*t-(T-d*d)/2
  linarith only [a,sq₀]


end Frankl.QuarterFC
