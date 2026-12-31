module

public import Frankl.ThirtyOneCharges

/-!
# Summing prices while retaining the gain on one column
-/

@[expose] public section
namespace Frankl.NearQuarter
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m l t u v w x y z s T r N : ℝ} {D R : CubeFamily α}
variable {f g : α → ℝ} {k n : ℕ}
variable {F G : α → CubeFamily α}
variable {q L B₀ μ A₀ U₀ : α → ℝ} {W₀ H₀ J : ℝ}

lemma sum_prices (p : Peak V j g d e s) (sq₀ : ∑ i ∈ V, (g i)^2 = T)
    (c : ∀ i ∈ V, 1/2+1/192+g i-A₀ i-U₀ i ≤ q i)
    (b : 1/2+1/192+d-A₀ j-U₀ j+a ≤ q j) :
    s/2+s/192+T+d*a ≤ dot V g q + dot V g A₀ + dot V g U₀ := by
  have r := sum_le_sum (s:=V.erase j) fun i hi =>
    mul_le_mul_of_nonneg_left (c i (mem_of_mem_erase hi)) (p.rest_weight.pos i hi)
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,← sq,p.rest_weight.total] at r
  have z : 0 ≤ d := p.head ▸ p.pos j p.here
  rw [← sum_erase_add _ _ p.here,p.head] at sq₀
  unfold dot
  rw [← sum_erase_add _ _ p.here,← sum_erase_add V (fun i => g i*A₀ i) p.here,
    ← sum_erase_add V (fun i => g i*U₀ i) p.here,p.head]
  linarith only [r,sq₀,mul_le_mul_of_nonneg_left b z]

lemma sum_peak (p : Peak V j g d e s) (sq₀ : ∑ i ∈ V, (g i)^2 = T)
    (v : ∀ i ∈ V.erase j, f i ≤ a-b*g i) :
    dot V g f ≤ d*f j+(s-d)*a-b*(T-d*d) := by
  have x : dot (V.erase j) g (fun i => f i-a) ≤ ∑ i ∈ V.erase j, -b*(g i)^2 := by
    refine sum_le_sum fun i hi => ?_
    dsimp only
    linarith only [mul_le_mul_of_nonneg_left (v i hi) (p.rest_weight.pos i hi)]
  rw [← mul_sum] at x
  rw [← sum_erase_add _ _ p.here,p.head] at sq₀
  rw [p.shift_dot f a]
  linarith only [x,congrArg (fun x => b*x) sq₀]

lemma sum_bound (p : Peak V j g d e s) (b : ∀ i ∈ V.erase j, f i ≤ a) :
    dot V g f ≤ d*f j+(s-d)*a := by
  rw [p.shift_dot f a]
  exact add_le_of_nonpos_right (sum_nonpos fun i hi =>
    mul_nonpos_of_nonneg_of_nonpos (p.rest_weight.pos i hi) (sub_nonpos.mpr (b i hi)))

lemma sum_second (p : Peak V j g d e s) (hi : i ∈ V.erase j) (v : g i = e)
    (b : ∀ k ∈ V.erase j, f k ≤ a) (z : f i ≤ c) :
    dot V g f ≤ d*f j+e*c+(s-d-e)*a := by
  rw [p.shift_dot f a]
  have w : ∑ k ∈ (V.erase j).erase i, g k*(f k-a) ≤ 0 :=
    sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos
      (p.rest_weight.pos _ (mem_of_mem_erase hk)) (sub_nonpos.mpr (b k (mem_of_mem_erase hk)))
  unfold dot
  rw [← sum_erase_add _ _ hi,v]
  linarith only [w,mul_le_mul_of_nonneg_left z p.nonneg]


end Frankl.NearQuarter
