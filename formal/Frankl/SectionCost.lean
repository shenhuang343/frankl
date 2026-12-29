module

public import Frankl.HighRegion

/-!
# A weighted comparison with a bound on the larger missing section
-/

@[expose] public section
namespace Frankl.DeepFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC
open SharpFC (between Bonus)

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t d x y z : ℝ}

lemma no_deficit (l : 11/40 ≤ h) (u : h ≤ 2/3) (k : Shape h s t d)
    (j : Sides h d s) (g : Admissible (2*d) y)
    (e : 4*h*(1-h)+y/4-d+2*d^2 ≤ s+2*t) : ¬Deficit h s d y (weight h) := by
  intro r
  rcases le_total d (1/6) with m|m
  · exact (tiny_direction l u k g e m).not_ge r.regular
  obtain ⟨a,b,v,w,c,p⟩ := j
  have q := (between w).2
  rcases le_total h (3/8) with s₁|s₁
  · rw [weight_low s₁] at r
    exact blockA v w c g p l s₁ m k.upper q r
  rcases le_total h (33/80) with s₂|s₂
  · rw [weight_middle s₁ s₂] at r
    exact blockB v w c g p s₁ s₂ m k.upper q r
  rw [weight_high s₂] at r
  exact blockC v w c g p s₂ u m k.upper q r

structure Costs (h s t d z : ℝ) : Prop where
  regular : (345-280*h)*s+280*t ≤ z
  raised : (345-280*h)*s+280*t+(15-200*(h-d))*d ≤ z
  least : 268*s+(92-480*(h-d))*d ≤ z
  floor : 268*s ≤ z

theorem comparison (l : 11/40 ≤ x) (b : x ≤ h) (u : h ≤ 1)
    (k : Shape h s t d) (j : Sides h d s) (q : Bonus h s t d) (c : Costs h s t d z) :
    weight x * (1-h) ≤ z ∧ (z ≤ weight x * (1-h) → h = 1 ∨ d = 1/2) := by
  have m := mul_le_mul_of_nonneg_right (weight_mono b) (sub_nonneg.mpr u)
  rcases le_total (2/3) h with a|a
  · rw [weight_high (h:=h) (by linarith only [a])] at m
    have w := k.profile.reflect.small (by linarith only [a])
    refine ⟨by linarith only [c.floor,w,u,m],fun f => Or.inl ?_⟩
    linarith only [c.floor,w,u,m,f]
  obtain ⟨y,g,p⟩ := q
  rcases lt_or_ge d (1/2) with r|r
  · have w : weight h*(1-h) < z := by
      by_contra! b₀
      apply no_deficit (l.trans b) a k j g p
      refine ⟨?_,?_,?_,?_,r⟩
      · unfold basic
        linarith only [p,b₀,c.regular]
      · unfold basic
        linarith only [p,b₀,c.raised]
      · linarith only [b₀,c.least]
      linarith only [b₀,c.raised,k.improved]
    exact ⟨m.trans w.le,fun f => ((m.trans_lt w).not_ge f).elim⟩
  have e := (between g).2
  have x₀ : d = 1/2 := by linarith only [e,r]
  obtain ⟨_,_,_,b₀,_⟩ := k.sides
  have t : h = 1/2 := by linarith only [k.upper,r,(between b₀).2]
  have w := k.profile.unit (by linarith only [t])
  refine ⟨m.trans ?_,fun _ => Or.inr x₀⟩
  rw [weight_high (by linarith only [t])]
  have y₀ := c.least
  rw [t,x₀] at y₀
  linarith only [t,w,y₀]

end Frankl.DeepFC
