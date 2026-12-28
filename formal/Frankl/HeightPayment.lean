module

public import Frankl.LevelCrossing

/-!
# Combining a plateau, a steeper interval and the entry payments
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b e t u v ρ γ T : ℝ} {E : α → CubeFamily α}

noncomputable def change (V : Finset α) (C : CubeFamily α) (t : ℝ) :=
  varSum V (capped C t)

lemma zero_change (V : Finset α) (C : CubeFamily α) :
    change V C 0 = 0 ∧ height C 0 = 0 := by
  have eq : capped C 0 = fun _ => 0 := funext fun X =>
    min_eq_right (Classes.nonneg C X)
  simp [change,eq,varSum,height]

lemma single (c : Closed C) (p : C ⊆ V.powerset) (h : Expands #V #(domain C) ρ)
    (t0 : 0 ≤ t) : ρ*height C t ≤ change V C t := by
  have g := across c p le_rfl t0 (plain c h le_rfl t)
  change _ ≤ change V C t - change V C 0 at g
  rw [(zero_change V C).1,(zero_change V C).2] at g
  linarith only [g]

structure Order (u v t e a b : ℝ) : Prop where
  pos : 0 ≤ a
  fst : a ≤ b
  snd : b ≤ e
  trd : e ≤ t
  plateau : a=b ∨ b ≤ v
  steep : e=t ∨ u ≤ e

theorem intervals (c : Closed C) (p : C ⊆ V.powerset) (d : 3*#(domain C) ≤ 2^#V)
    (l : Narrow V C u) (k : Wide V C v) (r : Order u v t e a b) :
    2*height C t + (height C t-height C e) - 2*(height C b-height C a)
        + 2^#V/2*(b-a) ≤ change V C t := by
  have g : Expands #V #(domain C) 2 := by
    intro j y
    exact_mod_cast small_levels d _ y
  have a0 := r.pos
  have b0 := a0.trans r.fst
  have e0 := b0.trans r.snd
  have x := single c p g a0
  have y : 2^#V/2*(b-a) ≤ change V C b-change V C a := by
    rcases r.plateau with z|z
    · rw [z,sub_self,mul_zero,sub_self]
    have q := across c p a0 r.fst (flat c k z a0 d)
    rw [zero_mul,zero_add] at q
    exact q
  have z : 2*(height C e-height C b) ≤ change V C e-change V C b := by
    simpa only [change,zero_mul,add_zero] using across c p b0 r.snd (plain c g b0 e)
  have j : 3*(height C t-height C e) ≤ change V C t-change V C e := by
    rcases r.steep with w|w
    · rw [w,sub_self,mul_zero,sub_self]
    simpa only [change,zero_mul,add_zero] using across c p e0 r.trd (steep l w t)
  linarith only [x,y,z,j]

def Debited (V : Finset α) (C : CubeFamily α) (T γ : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → change V C t - (∑ X ∈ C, unpaid t γ #(gens C X)) ≤ T

theorem charged {i j : ℕ} (c : Closed C) (m : Matches V C E) (a : C ⊆ V.powerset)
    (s : Admits V E i j) (u : i ≤ j) (v : 0 < j) :
    Debited V C (∑ X ∈ C, ((#V:ℝ)-2*#X)) ((i:ℝ)/j) := by
  intro t ht
  have y := payment c m a s v ht
  have g := remaining m a t (γ:=(i:ℝ)/j) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact_mod_cast u))
  have e : varSum V (cut C t) + varSum V (capped C t) = varSum V (w C) := by
    unfold varSum
    rw [variation,variation,variation,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [← mul_add,Truncation.combine]
  rw [← Classes.bias m a]
  unfold change
  unfold varSum at *
  linarith only [e,g,y]



theorem payment_dual {i j : ℕ} (p : B ⊆ V.powerset) (h : Stable A B)
    (s : Admits V (avoid V A B) i j) (u : i ≤ j) (v : 0 < j) :
    Debited V (dual V B) (surplus V B) ((i:ℝ)/j) := by
  have e : ∑ X ∈ dual V B, ((#V:ℝ)-2*#X) = surplus V B := by
    rw [dual,sum_image (dual_inj p)]
    unfold surplus AverageGap.mass
    rw [mul_sum,mul_comm (#V:ℝ),← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine sum_congr rfl fun X x => ?_
    have y : (#(V \ X):ℝ) + #X = #V := by
      exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp (p x))
    linarith only [y]
  rw [← e]
  exact charged (dual_closed V h.1) (records p h) (dual_cube V B) s u v

lemma all_narrow (V : Finset α) (C : CubeFamily α) : Narrow V C 1 := by
  have e : (V.powerset.filter fun X => 1 < w C X) = ∅ :=
    filter_eq_empty_iff.mpr fun X _ => (bounded C X).not_gt
  unfold Narrow
  rw [e,card_empty,mul_zero]
  exact Nat.zero_le _

lemma all_wide (V : Finset α) (C : CubeFamily α) : Wide V C 0 := by
  have e : level V C 0 = V.powerset :=
    filter_eq_self.mpr fun X _ => Classes.nonneg C X
  unfold Wide
  rw [e,card_powerset]
  omega


end Frankl.LevelGap
