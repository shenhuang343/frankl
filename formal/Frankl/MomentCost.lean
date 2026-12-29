module

public import Frankl.ProfileSides

/-!
# From moments and edge profiles to a sufficient weighted price
-/

@[expose] public section
namespace Frankl.FinerFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h d s a b t x y : ℝ}

/-- The moment conditions on a cut in a nonempty cube. -/
structure Shape (h s t d : ℝ) : Prop where
  profile : Admissible h s
  sides : ∃ a b, Admissible (h-d) a ∧ Admissible (h+d) b ∧ s = d+(a+b)/2
  nonneg : 0 ≤ d
  upper : d ≤ h
  max_bound : t ≤ d*s
  moment : 4*h*(1-h) ≤ s+2*t
  improved : 4*h*(1-h)+d ≤ s+4*t

lemma Shape.choose (k : Shape h s t d) (l : 17/60 ≤ h) (u : h ≤ 1/2) :
    Basic h s ∨ Extra h s d := by
  obtain ⟨a,b,f,g,p⟩ := k.sides
  exact alternatives l u k.nonneg k.upper k.profile (by linarith only [k.moment,k.max_bound])
    f g p

lemma least_mark (k : Shape h s t d) (l : 17/60 ≤ h) (u : h ≤ 1/2)
    (cost : (3/5-h/2)*s+t/2 ≤ y) : (min h (17/40)+7/40)*(1-h) ≤ y := by
  rcases k.choose l u with z|z
  · unfold Basic at z
    linarith only [z,cost,k.moment]
  unfold Extra at z
  linarith only [z,cost,k.improved]

lemma usual_mark (k : Shape h s t d) (l : 1/2 ≤ h) (u : h ≤ 1)
    (cost : (7/40+max (17/40) x-h/2)*s+t/2 ≤ y) (base : 11/24*s ≤ y) :
    (7/40+x)*(1-h) ≤ y := by
  by_cases a : 0 ≤ 7/40+max (17/40) x-h/2-1/4
  · have w := mul_le_mul_of_nonneg_left (k.profile.reflect.unit (by linarith only [l])) a
    have p := sub_nonneg.mpr u
    linarith only [k.moment,cost,w,mul_le_mul_of_nonneg_right (le_max_right (17/40) x) p,
      mul_le_mul_of_nonneg_right l p]
  have b : 2/3 ≤ h := by linarith only [a,le_max_left (17/40) x]
  have m := k.profile.reflect.small (by linarith only [b])
  have z : 7/40+x ≤ 11/12 := by linarith only [u,a,le_max_right (17/40) x]
  linarith only [m,base,mul_le_mul_of_nonneg_right z (sub_nonneg.mpr u)]

theorem estimate (k : Shape h s t d) (l : 17/60 ≤ x) (v : x ≤ h) (u : h ≤ 1)
    (cost : (7/40+max (17/40) x-h/2)*s+t/2 ≤ y) (base : 11/24*s ≤ y) :
    (7/40+x)*(1-h) ≤ y := by
  rcases le_total (1/2) h with big|small
  · exact usual_mark k big u cost base
  rcases le_total x (17/40) with z|z
  · rw [max_eq_left z] at cost
    have t := least_mark k (l.trans v) small (by linarith only [cost] :
      (3/5-h/2)*s+t/2 ≤ y)
    linarith only [t,mul_le_mul_of_nonneg_right (le_min v z) (sub_nonneg.mpr u)]
  rw [max_eq_right z] at cost
  have e := least_mark k (l.trans v) small (show (3/5-h/2)*s+t/2 ≤ y-(x-17/40)*s by
    linarith only [cost])
  rw [min_eq_right (z.trans v)] at e
  have r := k.profile.reflect.unit (by linarith only [z,v])
  linarith only [e,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr z)]

end Frankl.FinerFC
