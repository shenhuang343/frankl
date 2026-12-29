module

public import Frankl.MeanMinimum
public import Frankl.InsideBound

/-!
# Upper face estimates conditioned on the increasing subfamily
-/

@[expose] public section
namespace Frankl.QuarterMean
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents ClassAverage EdgeStability MinimumShadow Classes Truncation LevelGap WeakBias SharpMean FullRows

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


/-- Restrictions on S(u) using the shadow h and the increasing part y of B.
All arguments except T are unnormalized cardinalities. -/
structure Caps (N h y b T : ℝ) : Prop where
  q2 : 2*b-T ≤ 73/1000*N
  q2x : 115/1000*h ≤ y → 2*b-T ≤ 63/1000*N
  q2a : h ≤ 21/100*N → 2*b-T ≤ 47/1000*N
  q2b : h ≤ 23/100*N → 2*b-T ≤ 56/1000*N
  q2c : h ≤ 24/100*N → 2*b-T ≤ 59/1000*N
  h5 : y ≤ 22/100*N → 5/2*b-T ≤ 158/1000*N
  h3x : 11/100*h ≤ y → 3/2*b-T ≤ 13/1000*N
  q9 : 9/4*b-T ≤ 115/1000*N
  q9a : h ≤ 27/100*N → 9/4*b-T ≤ 86/1000*N
  q9b : h ≤ 30/100*N → 9/4*b-T ≤ 99/1000*N
  q9y : y ≤ 12/100*N → 9/4*b-T ≤ 106/1000*N
  q5 : 5/4*b-T ≤ 24/1000*N
  q5x : 6/100*h ≤ y → 5/4*b-T ≤ 9/1000*N
  q5a : 31/1000*h ≤ y → 5/4*b-T ≤ 17/1000*N
  q5b : 45/1000*h ≤ y → 5/4*b-T ≤ 14/1000*N
  q1 : b-T ≤ 18/1000*N
  q1a : 17/1000*h ≤ y → b-T ≤ 134/10000*N
  q1b : 23/1000*h ≤ y → b-T ≤ 11/1000*N
  q1c : 27/1000*h ≤ y → b-T ≤ 10/1000*N

/-- The five earlier estimates together with the nineteen projected estimates. -/
structure Rule (α : Type*) [DecidableEq α] : Prop where
  plain : FaceRule α
  extra : ∀ (V : Finset α) (A B : CubeFamily α), A ⊆ V.powerset → B ⊆ V.powerset →
    Stable A B → 3*#(cone V B) ≤ 2^#V → Controls V A B →
    Caps (2^#V) #(cone V B) #(FullRows.inside V B) #B (surplus V B)

/-- Control of the projected increasing parts. x is the lower part's size
in dimension n, X the whole family's size of this type in dimension n+1. -/
structure Cross (N h y x X : ℝ) : Prop where
  pos : 0 < N
  nonneg : 0 ≤ h
  first : y ≤ X
  below : ∀ {d : ℝ}, d*N ≤ x → d*h ≤ y
  outer : ∀ {d u : ℝ}, 0 ≤ d → d*N ≤ x → u*N ≤ h → d*u*(2*N) ≤ X

lemma cross_parts {N h x y z : ℝ} (p : 0 < N) (f : 0 ≤ h) (c : x*h ≤ z*N)
    (q : 0 ≤ z) (b : z ≤ y) : Cross N h y x (z+y) := by
  have lo {d : ℝ} (u : d*N ≤ x) : d*h ≤ z := by
    apply le_of_mul_le_mul_right _ p
    linarith only [c,mul_le_mul_of_nonneg_right u f]
  refine ⟨p,f,by linarith only [q],fun e => (lo e).trans b,?_⟩
  intro d u w a t
  linarith only [lo a,b,mul_le_mul_of_nonneg_left t w]

theorem projection (hi : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset)
    (s : Stable A B) :
    Cross (2^#V) #(cone V B) #(FullRows.inside V B) #(FullRows.inside V A)
      #(FullRows.inside (insert i V) (stack i A B)) := by
  have t := correlation (A:=A) b
  rw [bridge s] at t
  rw [stacked a b hi,stack_size hi (inter_subset_left.trans (FullRows.high V A).1)
    (FullRows.high V B).1,Nat.cast_add]
  exact cross_parts (by positivity) (by positivity) (by exact_mod_cast t)
    (by positivity) (Nat.cast_le.mpr (card_le_card inter_subset_right))

end Frankl.QuarterMean
