module

public import Frankl.ActiveOffers

/-!
# A relative strict margin after O(n / a) deletions without height bands
-/

@[expose] public section
namespace Frankl.FiniteThreshold
open Finset LocalWeights StopEvents Classes SingleFace Restricted FactorCosts DegreeBound FourLevels

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {y : α → ℝ} {r : ℕ} {q : ℝ}
variable {a : ℕ}

def Margin (V : Finset α) (F : CubeFamily α) (C : ℝ) :=
  ∃ c W, ValidSets F c W ∧ ∃ p, ∀ i ∈ V, 0 < p i ∧ p i ≤
    C*(p i - spend F c W p i)

theorem independent_margin (p : P ⊆ V.powerset) (v : Uniform P r) (h : 2 ≤ r)
    (g : V.Nonempty) (l : SimpleLinks V P) (f : ¬FC V P)
    (b : Common q r) (z : 0 < a) :
    ∃ F ⊆ P, (a+1)*(#P-#F) ≤ #V ∧ Margin V F (relativeFactor a q (den r)) := by
  obtain ⟨y,u,y',w⟩ := simultaneous p g l f
  let c := desired y
  let W := bestAt y
  let H := contribution c W
  have d := active_valid v h y
  have j := d.pieces v b V
  have e (X : Finset α) (x : X ∈ P) (i : α) (t : i ∈ X) :
      rate y (X.erase i) < y i := lt_of_le_of_lt
    (single_le_sum (f:=fun T => rate y (T.erase i))
      (fun _ _ => price_nonneg u _) (mem_filter.mpr ⟨x,t⟩))
    (w _ (mem_powerset.mp (p x) t))
  have t : Controlled V (aggregate P H) y (den r) :=
    controlled_best v h (fun _ x i m => y' _ (mem_powerset.mp (p x) m)) e
  have s (i : α) (m : i ∈ V) : applyTo V (aggregate P H) y i < y i := by
    rw [aggregate_sum]
    change (∑ X ∈ P, applyTo V (contribution (desired y) (bestAt y) X) y i) < y i
    rw [d.prices p,spend]
    apply lt_of_le_of_lt _ (w i m)
    apply sum_le_sum_of_subset_of_nonneg
    · intro X x
      exact mem_filter.mpr ⟨(mem_filter.mp x).1,(d X (mem_filter.mp x).1).1
        (mem_filter.mp x).2⟩
    exact fun X _ _ => price_nonneg u _
  obtain ⟨y₁,R,r',c'⟩ := j.normalize g (den_gt h).le b.1 b.2.1 y' t s
  obtain ⟨F,o,d',x,xx⟩ := j.relative r' c' z
  have v' : ValidSets F c W := fun X t => d X (o t)
  refine ⟨F,o,d',c,W,v',x,fun i m => ?_⟩
  rw [← v'.prices (o.trans p)]
  exact xx _ m

end Frankl.FiniteThreshold
