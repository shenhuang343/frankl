module

public import Frankl.PairSecant

/-!
# The two-section inequality for the curve
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}

lemma step_ends (l : 0 ≤ x) (u : x ≤ 1/2) :
    2*curve x ≤ curve (x - min x (1/4)) + curve (x + min x (1/4)) +
      2*(min x (1/4) + (min x (1/4))^2) := by
  rcases le_total x (1/4) with h|h
  · rw [min_eq_left h]
    exact full_span l h
  rw [min_eq_right h]
  linarith only [wide u le_rfl h]

lemma inner (l : 0 ≤ d) (g : d ≤ x) (u : x ≤ 1/2) (b : d ≤ 1/4) :
    2*curve x ≤ curve (x-d)+curve (x+d)+2*(d+d^2) := by
  rcases le_total (1/8) (x-d) with h|h
  · exact interior h u l b
  obtain ⟨t,w⟩ := support (x:=x+d) (by linarith only [g,l]) (by linarith only [u,b])
  let L := 37/8 - 8*(x-d) - t - 2 - 4*d
  have le (e : ℝ) :
      curve (x-e)+curve (x+e)+2*(e+e^2) ≤
      curve (x-d)+curve (x+d)+2*(d+d^2) + L*(d-e) := by
    have z := (ceiling (x-e)).1
    rw [small (sub_nonneg.mpr g) h]
    unfold L start at *
    linarith only [z,w (x+e),sq_nonneg (d-e)]
  rcases le_total L 0 with a|a
  · have p := le 0
    rw [sub_zero,add_zero] at p
    linarith only [p,mul_nonpos_of_nonpos_of_nonneg a l]
  linarith only [le (min x (1/4)),step_ends (l.trans g) u,
    mul_nonpos_of_nonneg_of_nonpos a (sub_nonpos.mpr (le_min g b))]

noncomputable def priceStep (d : ℝ) := max (d+d^2) (3*d/4+2*d^2)

lemma one_side (l : 0 ≤ d) (g : d ≤ x) (u : x ≤ 1/2) :
    curve x ≤ (curve (x-d)+curve (x+d))/2 + priceStep d := by
  unfold priceStep
  rcases le_total d (1/4) with h|h
  · linarith only [inner l g u h,le_max_left (d+d^2) (3*d/4+2*d^2)]
  linarith only [wide u h g,le_max_right (d+d^2) (3*d/4+2*d^2)]

theorem bellman (l : 0 ≤ d) (g : d ≤ x) (u : x+d ≤ 1) :
    curve x ≤ (curve (x-d)+curve (x+d))/2 + priceStep d := by
  rcases le_total x (1/2) with h|h
  · exact one_side l g h
  have v := one_side l (show d ≤ 1-x by linarith only [u]) (by linarith only [h])
  rw [show 1-x-d=1-(x+d) by ring,show 1-x+d=1-(x-d) by ring,
    reflect,reflect,reflect,add_comm (curve (x+d))] at v
  exact v

end Frankl.PairFC
