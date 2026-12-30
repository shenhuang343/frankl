module

public import Frankl.PairBaseCost

/-!
# First and second sections of the cut
-/

@[expose] public section
namespace Frankl.PairFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ}

structure Cut (V : Finset α) (D : CubeFamily α) : Prop where
  fit : D ⊆ V.powerset
  rises : Rising V D

lemma Cut.profile (w : Cut V D) :
    Admissible (1-QuarterFC.level V D) (rim V D) := rim_profile w.fit w.rises

lemma Cut.low (w : Cut (insert i V) D) : Cut V (face₀ V D) :=
  ⟨filter_subset ..,low_rises i w.rises⟩

lemma Cut.high (w : Cut (insert i V) D) : Cut V (face₁ i V D) :=
  ⟨filter_subset ..,high_rises w.rises⟩

lemma Cut.included (w : Cut (insert i V) D) : face₀ V D ⊆ face₁ i V D := nested w.rises

lemma Cut.decompose (w : Cut (insert i V) D) (o : i ∉ V) (f : α → ℝ) :
    2*QuarterFC.level (insert i V) D =
      QuarterFC.level V (face₀ V D) + QuarterFC.level V (face₁ i V D) ∧
    2*cash (insert i V) D f =
      (QuarterFC.level V (face₁ i V D)-QuarterFC.level V (face₀ V D))*f i +
      cash V (face₀ V D) f + cash V (face₁ i V D) f := by
  have l := size_split o w.low.fit w.high.fit
  have h := cash_split o w.low.fit w.high.fit f
  rw [← EdgeStability.split o w.fit] at l h
  constructor <;> linarith only [l,h]

lemma nested_high (i : α) (V : Finset α) (a : A ⊆ B) :
    face₁ i V A ⊆ face₁ i V B :=
  fun _ x => mem_face₁.mpr ⟨(mem_face₁.mp x).1,a (mem_face₁.mp x).2⟩

theorem first (w : Rich V A f) (o : i ∉ V) (e : f i = 33)
    (y : Cut (insert i V) D) (l : A ⊆ face₁ i V D) :
    33*(1-QuarterFC.level (insert i V) D) ≤ cash (insert i V) D f := by
  obtain ⟨a,b⟩ := y.decompose o f
  rw [e] at b
  linarith only [a,b,w.payment l y.high.fit y.high.rises,
    cash_nonneg y.low.fit y.low.rises w.minimum]


theorem four_bills (a : Cut V A) (b : Cut V B) (c : Cut V C) (e : Cut V D)
    (l : A ⊆ B) (r : A ⊆ C) (p : B ⊆ D) (q : C ⊆ D)
    (g : 1-QuarterFC.level V D ≤ 1/4)
    (j : w ≤ 22-16*(1-QuarterFC.level V D)) (v : 18 ≤ w)
    (y : ∀ i ∈ V, 18 ≤ f i) :
    w*(4-QuarterFC.level V A-QuarterFC.level V B-QuarterFC.level V C-QuarterFC.level V D)
      ≤ 66*(QuarterFC.level V D-QuarterFC.level V A) + cash V A f + cash V B f +
        cash V C f + cash V D f := by
  have pos := (level_between a.fit).1
  have m := level_mono V l
  have n := level_mono V r
  have x := level_mono V p
  have z := level_mono V q
  have a₀ := floor_cash a.fit a.rises y
  have a₁ := floor_cash b.fit b.rises y
  have a₂ := floor_cash c.fit c.rises y
  have a₃ := floor_cash e.fit e.rises y
  have u := sub_nonneg.mpr (level_between e.fit).2
  rcases le_total (QuarterFC.level V A) (1/2) with h|h
  · have t := expense_low pos m n h v a.profile
    linarith only [t,part_price e.profile u g j,a₀,cash_nonneg b.fit b.rises y,
      cash_nonneg c.fit c.rises y,a₃]
  have t := expense_high h m n (by rw [sub_sub_cancel];exact x)
    (by rw [sub_sub_cancel];exact z) u g v (by linarith only [j,u])
    a.profile b.profile c.profile e.profile
  linarith only [t,a₀,a₁,a₂,a₃]

end Frankl.PairFC
