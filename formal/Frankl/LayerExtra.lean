module

public import Frankl.LayerMix

/-!
# Stronger unmarked boundary rates for smaller shadows
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {z γ T : ℝ}

noncomputable def levelDFee :=
  mix (1/11) (fee 0 5 (3/5) (5/2) (1/2^2) (1/2^2) 0 0)
    (mix (2/10) (fee 0 5 (3/5) (5/2) (1/2^3) (1/2^3) 0 0)
    (mix (2/8) (fee 0 5 (3/5) (5/2) (1/2^4) (1/2^4) 0 0)
    (mix (3/6) (fee 0 5 (3/5) (5/2) (1/2^5) (1/2^5) 0 0)
    (fee 0 5 (3/5) (5/2) (1/2^6) (1/2^6) 0 0))))

theorem levelD_sound (h : Charges C T 5 (3/5) (5/2) 1 0) :
    Sound C 0 T (levelDFee) := by
  unfold levelDFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (by right;exact ⟨rfl,rfl⟩)
      ⟨(regular_pow 2 (by decide)),(.inl (regular_pow 2 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by norm_num) (by norm_num) (by norm_num) 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (by right;exact ⟨rfl,rfl⟩)
      ⟨(regular_pow 3 (by decide)),(.inl (regular_pow 3 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by norm_num) (by norm_num) (by norm_num) 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (by right;exact ⟨rfl,rfl⟩)
      ⟨(regular_pow 4 (by decide)),(.inl (regular_pow 4 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by norm_num) (by norm_num) (by norm_num) 0)
    (LevelGap.merge (component h (by constructor <;> norm_num) (by right;exact ⟨rfl,rfl⟩)
      ⟨(regular_pow 5 (by decide)),(.inl (regular_pow 5 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by norm_num) (by norm_num) (by norm_num) 0)
    (component h (by constructor <;> norm_num) (by right;exact ⟨rfl,rfl⟩)
      ⟨(regular_pow 6 (by decide)),(.inl (regular_pow 6 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by norm_num) (by norm_num) (by norm_num) 0)
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem levelD_pass : Pass (levelDFee) (1/125*5) := by
  constructor
  · norm_num
  · norm_num [levelDFee,mix,fee,tau,min_def,max_def]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [levelDFee,mix,fee,tau,min_def,max_def]

noncomputable def levelEFee :=
  mix (1/2) (fee 0 6 (1/2) 3 (1/2^0) (1/2^0) 0 0)
    (fee 0 6 (1/2) 3 (1/2^5) (1/2^5) 0 0)

theorem levelE_sound (h : Charges C T 6 (1/2) 3 1 0) :
    Sound C 0 T (levelEFee) := by
  unfold levelEFee
  exact LevelGap.merge (component h (by constructor <;> norm_num) (by right;exact ⟨rfl,rfl⟩)
      ⟨(regular_pow 0 (by decide)),(.inl (regular_pow 0 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by norm_num) (by norm_num) (by norm_num) 0)
    (component h (by constructor <;> norm_num) (by right;exact ⟨rfl,rfl⟩)
      ⟨(regular_pow 5 (by decide)),(.inl (regular_pow 5 (by decide))),(.inl regular_zero),(.inl regular_zero)⟩ (by norm_num) (by norm_num) (by norm_num) 0)
      (by norm_num) (by norm_num)

set_option maxHeartbeats 3000000 in
theorem levelE_pass : Pass (levelEFee) (1/125*6) := by
  constructor
  · norm_num
  · norm_num [levelEFee,mix,fee,tau,min_def,max_def]
  intro k a
  have p : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [levelEFee,mix,fee,tau,min_def,max_def]

end Frankl.LevelGap
