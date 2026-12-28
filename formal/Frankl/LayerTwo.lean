module

public import Frankl.LayerMix

/-!
# Weight choices for the score with coefficient two
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {z γ T : ℝ}

noncomputable def twoAFee (z γ : ℝ) :=
  fee 2 z γ 2 (1/2^0) (1/2^0) (1/2^1) (1/2^0)

theorem twoA_sound (h : Charges C T z γ 2 1 1) (r : Rates z γ) :
    Sound C 2 T (twoAFee z γ) := by
  unfold twoAFee
  exact component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 0 (by decide)),(.inl (regular_pow 0 (by decide))),(.inl (regular_pow 1 (by decide))),(.inl (regular_pow 0 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 2

set_option maxHeartbeats 3000000 in
theorem twoA_pass (r : Rates z γ) : Pass (twoAFee z γ) (14/125*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [twoAFee,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [twoAFee,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

noncomputable def twoBFee (z γ : ℝ) :=
  mix (1/2) (fee 2 z γ 2 (1/2^0) (1/2^1) 0 0)
    (fee 2 z γ 2 (1/2^1) (1/2^1) (1/2^2) (1/2^1))

theorem twoB_sound (h : Charges C T z γ 2 (1/2) (1/2)) (r : Rates z γ) :
    Sound C 2 T (twoBFee z γ) := by
  unfold twoBFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 0 (by decide)),(.inl (regular_pow 1 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 2)
    (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 1 (by decide)),(.inl (regular_pow 1 (by decide))),(.inl (regular_pow 2 (by decide))),(.inl (regular_pow 1 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 2)
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem twoB_pass (r : Rates z γ) : Pass (twoBFee z γ) (14/125*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [twoBFee,mix,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [twoBFee,mix,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

noncomputable def twoCFee (z γ : ℝ) :=
  mix (6/14) (fee 2 z γ 2 (1/2^0) (1/3) 0 0)
    (mix (1/8) (fee 2 z γ 2 (1/2^0) (1/3) (1/2^3) (1/2^2))
    (mix (2/7) (fee 2 z γ 2 (1/2^1) (1/3) (1/2^3) (1/2^2))
    (fee 2 z γ 2 (1/2^2) (1/2^2) 0 0)))

theorem twoC_sound (h : Charges C T z γ 2 (1/3) (1/4)) (r : Rates z γ) :
    Sound C 2 T (twoCFee z γ) := by
  unfold twoCFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 0 (by decide)),(.inr rfl),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 2)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 0 (by decide)),(.inr rfl),(.inl (regular_pow 3 (by decide))),(.inl (regular_pow 2 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 2)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 1 (by decide)),(.inr rfl),(.inl (regular_pow 3 (by decide))),(.inl (regular_pow 2 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 2)
    (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 2 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 2)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem twoC_pass (r : Rates z γ) : Pass (twoCFee z γ) (14/125*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [twoCFee,mix,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [twoCFee,mix,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

noncomputable def twoDFee (z γ : ℝ) :=
  mix (9/18) (fee 2 z γ 2 (1/2^0) (1/2^2) 0 0)
    (mix (2/9) (fee 2 z γ 2 (1/2^1) (1/2^2) 0 0)
    (mix (5/7) (fee 2 z γ 2 (1/2^2) (1/2^2) 0 0)
    (fee 2 z γ 2 (1/2^3) (1/2^3) 0 0)))

theorem twoD_sound (h : Charges C T z γ 2 (1/4) 0) (r : Rates z γ) :
    Sound C 2 T (twoDFee z γ) := by
  unfold twoDFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 0 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 2)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 1 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 2)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 2 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 2)
    (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 3 (by decide)),(.inl (regular_pow 3 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 2)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem twoD_pass (r : Rates z γ) : Pass (twoDFee z γ) (14/125*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [twoDFee,mix,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [twoDFee,mix,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

end Frankl.LevelGap
