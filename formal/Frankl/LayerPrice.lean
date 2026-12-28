module

public import Frankl.HeightPayment

/-!
# An upper bound for a class score at a specified crossing
-/

@[expose] public section
namespace Frankl.LevelGap
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {a b e t u v β γ z L T : ℝ}

noncomputable def fee (L z γ β t e a b x y : ℝ) :=
  L-β*min 1 (t*x)+(1-γ*tau (t*x))*y - (min 1 (t*x)-min 1 (e*x))
    + 2*(min 1 (b*x)-min 1 (a*x))-z/2*(b-a)*x

/-- When the base rate differs from two, only use the first term
with the given base rate. -/
def Charges (C : CubeFamily α) (T z γ β u v : ℝ) :=
  ∀ L t e a b, Order u v t e a b → (β = 2 ∨ e=t ∧ a=b) →
    L*#C-T ≤ ∑ X ∈ C, fee L z γ β t e a b #(gens C X) (omissions #(gens C X))

lemma fees (C : CubeFamily α) (L z γ β t e a b : ℝ) :
    (∑ X ∈ C, fee L z γ β t e a b #(gens C X) (omissions #(gens C X))) =
      L*#C - β*height C t + (∑ X ∈ C, unpaid t γ #(gens C X))
      - (height C t-height C e)+2*(height C b-height C a)
      - z/2*(b-a)*#(domain C) := by
  rw [← volume,Nat.cast_sum,mul_sum]
  unfold fee unpaid height
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

lemma price (c : Closed C) (p : C ⊆ V.powerset) (d : 3*#(domain C) ≤ 2^#V)
    (k : Debited V C T γ) (y : z*#(domain C) = 2^#V)
    (m : Narrow V C u) (w : Wide V C v) :
    Charges C T z γ 2 u v := by
  intro L t e a b r _
  have h := k t (((r.pos.trans r.fst).trans r.snd).trans r.trd)
  have g := intervals c p d m w r
  rw [fees,show z/2*(b-a)*#(domain C) = (2:ℝ)^#V/2*(b-a) by rw [← y];ring]
  linarith only [h,g]

lemma extra (c : Closed C) (p : C ⊆ V.powerset) (g : Expands #V #(domain C) β)
    (k : Debited V C T γ) (z : ℝ) (y : 2 < β) :
    Charges C T z γ β 1 0 := by
  intro L t e a b r m
  obtain ⟨rfl,rfl⟩ := m.resolve_left y.ne'
  have s := (r.pos.trans r.fst).trans r.snd
  rw [fees,sub_self,sub_self,sub_self]
  linarith only [k _ s,single c p g s]


end Frankl.LevelGap
