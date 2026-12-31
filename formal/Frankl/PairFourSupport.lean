module

public import Frankl.PairFourPattern

/-!
# Recovering a subcube from its fixed coordinates
-/

@[expose] public section
namespace Frankl.PairFour
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

lemma all_fixed (d : Cut V D) (s : Support V D U) (h : lack U (face₀ U D) = 1) :
    D = touch V (V \ U) := by
  have b : face₀ U D = ∅ := by
    rw [lack,sub_eq_self] at h
    rw [QuarterFC.level,div_eq_zero_iff] at h
    exact card_eq_zero.mp (Nat.cast_eq_zero.mp (h.resolve_right (by positivity)))
  have e := s.same d.fit
  rw [b,sdiff_empty] at e
  rw [touch,Finset.sdiff_sdiff_eq_self s.sub,← e,Finset.sdiff_sdiff_eq_self d.fit]

lemma Small.flat (b : Small V E) (s : Support V E U) : rim U (face₀ U E) = 0 := by
  rw [← entries]
  refine sum_eq_zero fun i h => ?_
  have u := (b.pattern (s.sub h)).resolve_left (ne_of_lt (s.active i h))
  change imbalance U (face₀ U E) i = 0
  rw [s.direction b.cut h,u,mul_zero]

lemma Small.full (b : Small V E) (s : Support V E U) : lack U (face₀ U E) = 1 := by
  have g := s.cut b.cut
  have a : 0 < lack U (face₀ U E) := by
    rw [s.size b.cut,b.size]
    positivity
  apply le_antisymm (lack_bounds g.fit).2
  by_contra! h
  have z := (nonempty_cost g (show 0 < QuarterFC.level U (face₀ U E)
    by unfold lack at h; linarith only [h]) (by unfold lack at a;linarith only [a])).2
  rw [b.flat s] at z
  have n : 0 < #U := card_pos.mpr (nonempty_of_interior g a h)
  exact (show (0:ℝ) < #U/2^#U by positivity).not_ge z

lemma four_eq (a : (2:ℝ)^k = 16) : k = 4 := by
  have h : (2:ℕ)^k = 16 := by exact_mod_cast a
  rcases lt_trichotomy k 4 with l|l|l
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 3 by omega)
    omega
  · exact l
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k by omega)
  omega

theorem Small.pattern_eq (b : Small V E) :
    ∃ W ⊆ V, #W = 4 ∧ E = touch V W := by
  obtain ⟨U,s⟩ := support_exists b.cut
  have x := b.full s
  refine ⟨_,sdiff_subset,?_,all_fixed b.cut s x⟩
  rw [s.size b.cut,b.size] at x
  exact four_eq (by linarith only [x])


end Frankl.PairFour
