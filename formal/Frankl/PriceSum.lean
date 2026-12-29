module

public import Frankl.ColumnPrices

/-!
# Summing over the cut with one distinguished direction
-/

@[expose] public section
namespace Frankl.SharpFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b c h : ℝ} {g q : α → ℝ}

omit [DecidableEq α] in
/-- A linear lower bound in every direction and a separate comparison in one. -/
lemma add_one (iV : i ∈ V)
    (pos : ∀ j ∈ V, 0 ≤ g j)
    (every : ∀ j ∈ V, a+b*g j ≤ q j)
    (one : a+b*g i+c ≤ q i) :
    a*(∑ j ∈ V, g j) + b*(∑ j ∈ V, (g j)^2) + c*g i ≤ ∑ j ∈ V, q j*g j := by
  have e : ∀ j ∈ V, 0 ≤ q j*g j - a*g j - b*(g j)^2 := by
    intro j u
    linarith only [mul_le_mul_of_nonneg_right (every j u) (pos j u)]
  have s := single_le_sum e iV
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at s
  linarith only [s,mul_le_mul_of_nonneg_right one (pos i iV)]

omit [DecidableEq α] in
lemma sum_prices (iV : i ∈ V)
    (pos : ∀ j ∈ V, 0 ≤ g j)
    (lo : ∀ j ∈ V, 67/3 ≤ q j)
    (mid : ∀ j ∈ V, 29-24*h+24*g j ≤ q j)
    (hi : 30-36*h+36*g i ≤ q i) :
    Costs h (∑ j ∈ V, g j) (∑ j ∈ V, (g j)^2) (g i) (∑ j ∈ V, q j*g j) := by
  have free (j) (u : j ∈ V) : 67/3+0*g j ≤ q j := by simpa using lo j u
  constructor
  · simpa using add_one (c:=0) iV pos mid (by simpa using mid i iV)
  · exact add_one iV pos mid (by linarith only [hi])
  · have w := add_one (c:=23/3-36*(h-g i)) iV pos free (by linarith only [hi])
    linarith only [w]
  simpa using add_one (c:=0) iV pos free (by simpa using lo i iV)

theorem compare_sum (p : P ⊆ V.powerset) (r : Rising V P) (v : V.Nonempty)
    {x : ℝ} (l : 5/18 ≤ x) (u : x ≤ ((2:ℝ)^#V - #P) / 2^#V)
    (lo : ∀ j ∈ V, 67/3 ≤ q j)
    (mid : ∀ j ∈ V, 29-24*((2^#V - #P) / 2^#V)+24*(mark j P/2^#V) ≤ q j)
    (hi : ∀ j ∈ V, 30-36*((2^#V - #P) / 2^#V)+36*(mark j P/2^#V) ≤ q j) :
    price x * #P ≤ cost V q P ∧
    (cost V q P ≤ price x * #P → P = ∅ ∨ ∃ i ∈ V, 2*mark i P = 2^#V) := by
  obtain ⟨i,hiV,f⟩ := exists_max_image V (fun j => mark j P) v
  have m : (0:ℝ) < 2^#V := by positivity
  have w := from_mark p r (h:=((2:ℝ)^#V-#P)/2^#V) (s:=total V P/2^#V)
    (div_mul_cancel₀ _ m.ne') (div_mul_cancel₀ _ m.ne')
  have b : second V P ≤ mark i P * total V P := by
    rw [FinerFC.total,second,mul_sum]
    refine sum_le_sum (fun j hj => ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (f j hj) (mark_nonneg p r hj)
  have k := (sections p r hiV).normalize m w (mark_nonneg p r hiV) b (second_moment p r)
  have s := sum_prices hiV (fun j hj => div_nonneg (mark_nonneg p r hj) m.le) lo mid (hi i hiV)
  simp_rw [div_pow,← mul_div_assoc,← sum_div] at s
  have e := comparison l u (between w).2 k (bonus p r hiV) s
  rw [cost_eq p r,score]
  obtain ⟨f₁,f₂⟩ := e
  field_simp at f₁
  refine ⟨by linarith only [f₁],fun b₁ => ?_⟩
  rcases f₂ (by field_simp; linarith only [b₁]) with b₂|b₂
  · left
    field_simp at b₂
    exact card_eq_zero.mp (by exact_mod_cast (show (#P:ℝ) = 0 by linarith only [b₂]))
  right
  refine ⟨i,hiV,?_⟩
  field_simp at b₂
  linarith only [b₂]

end Frankl.SharpFC
