module

public import Frankl.SectionCost

/-!
# Charges on all columns and a correction at the maximum
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC
open SharpFC (between add_one bonus)

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b c h : ℝ} {g q : α → ℝ}

omit [DecidableEq α] in
lemma sum_weights (iV : i ∈ V)
    (pos : ∀ j ∈ V, 0 ≤ g j)
    (lo : ∀ j ∈ V, 268 ≤ q j)
    (mid : ∀ j ∈ V, 345-280*h+280*g j ≤ q j)
    (hi : 360-480*h+480*g i ≤ q i) :
    Costs h (∑ j ∈ V, g j) (∑ j ∈ V, (g j)^2) (g i) (∑ j ∈ V, q j*g j) := by
  have free (j) (u : j ∈ V) : 268+0*g j ≤ q j := by simpa using lo j u
  constructor
  · simpa using add_one (c:=0) iV pos mid (by simpa using mid i iV)
  · exact add_one iV pos mid (by linarith only [hi])
  · have w := add_one (c:=92-480*(h-g i)) iV pos free (by linarith only [hi])
    linarith only [w]
  simpa using add_one (c:=0) iV pos free (by simpa using lo i iV)

theorem compare_sum (p : P ⊆ V.powerset) (r : Rising V P) (v : V.Nonempty)
    {x : ℝ} (l : 11/40 ≤ x) (u : x ≤ ((2:ℝ)^#V - #P) / 2^#V)
    (lo : ∀ j ∈ V, 268 ≤ q j)
    (mid : ∀ j ∈ V, 345-280*((2^#V - #P) / 2^#V)+280*(mark j P/2^#V) ≤ q j)
    (hi : ∀ j ∈ V, 360-480*((2^#V - #P) / 2^#V)+480*(mark j P/2^#V) ≤ q j) :
    weight x * #P ≤ cost V q P ∧
    (cost V q P ≤ weight x * #P → P = ∅ ∨ ∃ i ∈ V, 2*mark i P = 2^#V) := by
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
  have s := sum_weights hiV (fun j hj => div_nonneg (mark_nonneg p r hj) m.le) lo mid (hi i hiV)
  simp_rw [div_pow,← mul_div_assoc,← sum_div] at s
  have e := comparison l u (between w).2 k (sides_maximum p r hiV f) (bonus p r hiV) s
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

end Frankl.DeepFC
