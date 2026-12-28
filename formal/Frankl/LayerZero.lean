module

public import Frankl.LayerMix

/-!
# Weight choices at zero for the larger shadows
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {z γ T : ℝ}

noncomputable def levelAFee (z γ : ℝ) :=
  mix (2/21) (fee 0 z γ 2 (1/2^2) (1/2^2) (1/2^6) (1/2^5))
    (mix (3/19) (fee 0 z γ 2 (1/2^3) (1/2^3) (1/2^6) (1/2^5))
    (mix (4/16) (fee 0 z γ 2 (1/2^4) (1/2^4) (1/2^6) (1/2^5))
    (mix (9/12) (fee 0 z γ 2 (1/2^5) (1/2^5) (1/2^6) (1/2^5))
    (fee 0 z γ 2 (1/2^6) (1/2^6) 0 0))))

theorem levelA_sound (h : Charges C T z γ 2 1 (1/32)) (r : Rates z γ) :
    Sound C 0 T (levelAFee z γ) := by
  unfold levelAFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 2 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl (regular_pow 6 (by decide))),(.inl (regular_pow 5 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 3 (by decide)),(.inl (regular_pow 3 (by decide))),(.inl (regular_pow 6 (by decide))),(.inl (regular_pow 5 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 4 (by decide)),(.inl (regular_pow 4 (by decide))),(.inl (regular_pow 6 (by decide))),(.inl (regular_pow 5 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 5 (by decide)),(.inl (regular_pow 5 (by decide))),(.inl (regular_pow 6 (by decide))),(.inl (regular_pow 5 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 6 (by decide)),(.inl (regular_pow 6 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 0)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem levelA_pass (r : Rates z γ) (top : z ≤ 5) : Pass (levelAFee z γ) (1/100*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [levelAFee,mix,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le,top]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [levelAFee,mix,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le,top]

noncomputable def levelBFee (z γ : ℝ) :=
  mix (2/22) (fee 0 z γ 2 (1/2^2) (1/2^5) 0 (1/2^6))
    (mix (2/20) (fee 0 z γ 2 (1/2^3) (1/2^5) 0 (1/2^6))
    (mix (3/18) (fee 0 z γ 2 (1/2^4) (1/2^5) 0 (1/2^6))
    (mix (4/15) (fee 0 z γ 2 (1/2^5) (1/2^5) 0 (1/2^6))
    (mix (10/11) (fee 0 z γ 2 (1/2^6) (1/2^6) 0 (1/2^6))
    (fee 0 z γ 2 0 0 0 0)))))

theorem levelB_sound (h : Charges C T z γ 2 (1/32) (1/64)) (r : Rates z γ) :
    Sound C 0 T (levelBFee z γ) := by
  unfold levelBFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 2 (by decide)),(.inl (regular_pow 5 (by decide))),(.inl regular_zero),(.inl (regular_pow 6 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 3 (by decide)),(.inl (regular_pow 5 (by decide))),(.inl regular_zero),(.inl (regular_pow 6 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 4 (by decide)),(.inl (regular_pow 5 (by decide))),(.inl regular_zero),(.inl (regular_pow 6 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 5 (by decide)),(.inl (regular_pow 5 (by decide))),(.inl regular_zero),(.inl (regular_pow 6 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 6 (by decide)),(.inl (regular_pow 6 (by decide))),(.inl regular_zero),(.inl (regular_pow 6 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨regular_zero,(.inl regular_zero),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 0)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem levelB_pass (r : Rates z γ) (top : z ≤ 5) : Pass (levelBFee z γ) (1/100*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [levelBFee,mix,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le,top]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [levelBFee,mix,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le,top]

noncomputable def levelCFee (z γ : ℝ) :=
  mix (2/25) (fee 0 z γ 2 (1/2^2) (1/2^6) 0 0)
    (mix (3/23) (fee 0 z γ 2 (1/2^3) (1/2^6) 0 0)
    (mix (3/20) (fee 0 z γ 2 (1/2^4) (1/2^6) 0 0)
    (mix (5/17) (fee 0 z γ 2 (1/2^5) (1/2^6) 0 0)
    (mix (6/12) (fee 0 z γ 2 (1/2^6) (1/2^6) 0 0)
    (fee 0 z γ 2 0 0 0 0)))))

theorem levelC_sound (h : Charges C T z γ 2 (1/64) 0) (r : Rates z γ) :
    Sound C 0 T (levelCFee z γ) := by
  unfold levelCFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 2 (by decide)),(.inl (regular_pow 6 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 3 (by decide)),(.inl (regular_pow 6 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 4 (by decide)),(.inl (regular_pow 6 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 5 (by decide)),(.inl (regular_pow 6 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 6 (by decide)),(.inl (regular_pow 6 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 0)
    (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨regular_zero,(.inl regular_zero),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 0)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem levelC_pass (r : Rates z γ) (top : z ≤ 5) : Pass (levelCFee z γ) (1/100*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [levelCFee,mix,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le,top]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [levelCFee,mix,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le,top]

end Frankl.LevelGap
