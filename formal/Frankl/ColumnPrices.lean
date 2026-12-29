module

public import Frankl.CappedPrice

/-!
# The three comparisons for piecewise column weights
-/

@[expose] public section
namespace Frankl.SharpFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t d x y z : ℝ}

lemma no_shortage (l : 5/18 ≤ h) (u : h ≤ 2/3) (k : Shape h s t d)
    (g : Admissible (2*d) y)
    (e : 4*h*(1-h)+y/4-d+2*d^2 ≤ s+2*t) : ¬Short h s d y (price h) := by
  intro r
  rcases le_total d (1/6) with m|m
  · exact (small_direction l u k g e m).not_ge r.regular
  obtain ⟨a,b,v,w,p⟩ := k.sides
  have q := (between w).2
  rcases le_total h (3/8) with s₁|s₁
  · rw [price_low s₁] at r
    exact blockA v w g p l s₁ m k.upper q r
  rcases le_total h (5/12) with s₂|s₂
  · rw [price_middle s₁ s₂] at r
    exact blockB v w g p s₁ s₂ m k.upper q r
  rw [price_high s₂] at r
  exact blockC v w g p s₂ u m k.upper q r

structure Costs (h s t d z : ℝ) : Prop where
  regular : (29-24*h)*s+24*t ≤ z
  raised : (29-24*h)*s+24*t+(1-12*(h-d))*d ≤ z
  least : 67*s+(23-108*(h-d))*d ≤ 3*z
  floor : 67/3*s ≤ z

theorem comparison (l : 5/18 ≤ x) (b : x ≤ h) (u : h ≤ 1)
    (k : Shape h s t d) (q : Bonus h s t d) (c : Costs h s t d z) :
    price x * (1-h) ≤ z ∧ (z ≤ price x * (1-h) → h = 1 ∨ d = 1/2) := by
  have m := mul_le_mul_of_nonneg_right (price_mono b) (sub_nonneg.mpr u)
  rcases le_total (2/3) h with a|a
  · rw [price_high (h:=h) (by linarith only [a])] at m
    have w := k.profile.reflect.small (by linarith only [a])
    refine ⟨by linarith only [c.floor,w,u,m],fun f => Or.inl ?_⟩
    linarith only [c.floor,w,u,m,f]
  obtain ⟨y,g,p⟩ := q
  rcases lt_or_ge d (1/2) with r|r
  · have w : price h*(1-h) < z := by
      by_contra! b₀
      apply no_shortage (l.trans b) a k g p
      refine ⟨?_,?_,?_,r⟩
      · unfold core
        linarith only [p,b₀,c.regular]
      · unfold core
        linarith only [p,b₀,c.raised]
      linarith only [b₀,c.least]
    exact ⟨m.trans w.le,fun f => ((m.trans_lt w).not_ge f).elim⟩
  have e := (between g).2
  have x₀ : d = 1/2 := by linarith only [e,r]
  obtain ⟨_,_,_,b₀,_⟩ := k.sides
  have t : h = 1/2 := by linarith only [k.upper,r,(between b₀).2]
  have w := k.profile.unit (by linarith only [t])
  refine ⟨m.trans ?_,fun _ => Or.inr x₀⟩
  rw [price_high (by linarith only [t])]
  have y₀ := c.least
  rw [t,x₀] at y₀
  linarith only [t,w,y₀]

end Frankl.SharpFC
