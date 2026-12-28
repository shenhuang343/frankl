module

public import Frankl.LayerMix

/-!
# Weight choices for the score with coefficient one
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {z γ T : ℝ}

noncomputable def oneAFee (z γ : ℝ) :=
  mix (1/2) (fee 1 z γ 2 (1/2^0) (1/2^0) (1/2^3) (1/2^2))
    (fee 1 z γ 2 (1/2^2) (1/2^2) (1/2^3) (1/2^2))

theorem oneA_sound (h : Charges C T z γ 2 1 (1/4)) (r : Rates z γ) :
    Sound C 1 T (oneAFee z γ) := by
  unfold oneAFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 0 (by decide)),(.inl (regular_pow 0 (by decide))),(.inl (regular_pow 3 (by decide))),(.inl (regular_pow 2 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 2 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl (regular_pow 3 (by decide))),(.inl (regular_pow 2 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 1)
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem oneA_pass (r : Rates z γ) : Pass (oneAFee z γ) (37/1000*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [oneAFee,mix,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [oneAFee,mix,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

noncomputable def oneBFee (z γ : ℝ) :=
  mix (3/16) (fee 1 z γ 2 (1/2^0) (1/2^2) (1/2^4) (1/2^3))
    (mix (1/13) (fee 1 z γ 2 (1/2^0) (1/2^2) (1/2^5) (1/2^3))
    (mix (1/12) (fee 1 z γ 2 (1/2^1) (1/2^2) (1/2^4) (1/2^3))
    (mix (3/11) (fee 1 z γ 2 (1/2^2) (1/2^2) (1/2^4) (1/2^3))
    (mix (2/8) (fee 1 z γ 2 (1/2^3) (1/2^3) 0 0)
    (fee 1 z γ 2 (1/2^3) (1/2^3) (1/2^4) (1/2^3))))))

theorem oneB_sound (h : Charges C T z γ 2 (1/4) (1/8)) (r : Rates z γ) :
    Sound C 1 T (oneBFee z γ) := by
  unfold oneBFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 0 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl (regular_pow 4 (by decide))),(.inl (regular_pow 3 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 0 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl (regular_pow 5 (by decide))),(.inl (regular_pow 3 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 1 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl (regular_pow 4 (by decide))),(.inl (regular_pow 3 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 2 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl (regular_pow 4 (by decide))),(.inl (regular_pow 3 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 3 (by decide)),(.inl (regular_pow 3 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 3 (by decide)),(.inl (regular_pow 3 (by decide))),(.inl (regular_pow 4 (by decide))),(.inl (regular_pow 3 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 1)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem oneB_pass (r : Rates z γ) : Pass (oneBFee z γ) (37/1000*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [oneBFee,mix,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [oneBFee,mix,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

noncomputable def oneCFee (z γ : ℝ) :=
  mix (9/40) (fee 1 z γ 2 (1/2^0) (1/2^3) 0 0)
    (mix (3/31) (fee 1 z γ 2 (1/2^1) (1/2^3) (1/2^5) (1/2^4))
    (mix (5/28) (fee 1 z γ 2 (1/2^2) (1/2^3) (1/2^5) (1/2^4))
    (mix (6/23) (fee 1 z γ 2 (1/2^3) (1/2^3) 0 0)
    (mix (4/17) (fee 1 z γ 2 (1/2^3) (1/2^3) (1/2^5) (1/2^4))
    (fee 1 z γ 2 (1/2^4) (1/2^4) 0 0)))))

theorem oneC_sound (h : Charges C T z γ 2 (1/8) (1/16)) (r : Rates z γ) :
    Sound C 1 T (oneCFee z γ) := by
  unfold oneCFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 0 (by decide)),(.inl (regular_pow 3 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 1 (by decide)),(.inl (regular_pow 3 (by decide))),(.inl (regular_pow 5 (by decide))),(.inl (regular_pow 4 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 2 (by decide)),(.inl (regular_pow 3 (by decide))),(.inl (regular_pow 5 (by decide))),(.inl (regular_pow 4 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 3 (by decide)),(.inl (regular_pow 3 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 3 (by decide)),(.inl (regular_pow 3 (by decide))),(.inl (regular_pow 5 (by decide))),(.inl (regular_pow 4 (by decide)))⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 4 (by decide)),(.inl (regular_pow 4 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 1)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem oneC_pass (r : Rates z γ) : Pass (oneCFee z γ) (37/1000*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [oneCFee,mix,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [oneCFee,mix,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

noncomputable def oneDFee (z γ : ℝ) :=
  mix (2/8) (fee 1 z γ 2 (1/2^0) (1/2^4) 0 0)
    (mix (1/6) (fee 1 z γ 2 (1/2^1) (1/2^4) 0 0)
    (mix (1/5) (fee 1 z γ 2 (1/2^2) (1/2^4) 0 0)
    (mix (1/4) (fee 1 z γ 2 (1/2^3) (1/2^4) 0 0)
    (mix (2/3) (fee 1 z γ 2 (1/2^4) (1/2^4) 0 0)
    (fee 1 z γ 2 (1/2^5) (1/2^5) 0 0)))))

theorem oneD_sound (h : Charges C T z γ 2 (1/16) 0) (r : Rates z γ) :
    Sound C 1 T (oneDFee z γ) := by
  unfold oneDFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 0 (by decide)),(.inl (regular_pow 4 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 1 (by decide)),(.inl (regular_pow 4 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 2 (by decide)),(.inl (regular_pow 4 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 3 (by decide)),(.inl (regular_pow 4 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (LevelGap.merge (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 4 (by decide)),(.inl (regular_pow 4 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 1)
    (component h (by constructor <;> norm_num) (.inl rfl)
      ⟨(regular_pow 5 (by decide)),(.inl (regular_pow 5 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by linarith only [r.lo]) r.pos r.le 1)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem oneD_pass (r : Rates z γ) : Pass (oneDFee z γ) (37/1000*z) := by
  constructor
  · linarith only [r.lo]
  · norm_num [oneDFee,mix,fee,tau,min_def,max_def]
    linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [oneDFee,mix,fee,tau,min_def,max_def] <;>
      linarith only [r.lo,r.hi,r.first,r.second,r.third,r.pos,r.le]

end Frankl.LevelGap
