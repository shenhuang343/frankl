module

public import Frankl.PairFiniteBudget

/-!
# Two possible forms of a minimal violation
-/

@[expose] public section
namespace Frankl.PairFinite
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

lemma case_three (w : Case V A f D U) (b : 58 ≤ k) (x : lack V D*512 = k)
    (a : #(V \ U) = 3) : k = 64 := by
  have v := w.units.1
  have t := w.scaled x
  have s := w.budget x
  rw [a] at v t s
  obtain ⟨u,h⟩ := cut_profile (w.support.cut w.cut) v t
  change k ≤ 64 at u
  have y : PairEnumeration.budget 3 k ≤ 6 := by
    unfold PairEnumeration.budget fixedRate PairEnumeration.rate
    rw [ite_eq_left (show k ≤ 72 by omega),ite_eq_left (show k ≤ 72 by omega)]
    norm_num
    omega
  by_contra n
  have z := nonempty_boundary (show 0 < k by omega) (show k < 2^6 by omega)
  have f : 6 ≤ PairEnumeration.edges 6 k := by unfold PairEnumeration.edges; omega
  have q := (Nat.cast_le (α:=ℝ)).mpr (show PairEnumeration.budget 3 k ≤ PairEnumeration.edges (9-3) k by
    exact le_trans y f)
  exact s.not_ge (q.trans h)

theorem Case.fork (w : Case V A f D U) :
    (#(V \ U) = 3 ∧ lack V D = 1/8) ∨
    (#(V \ U) = 2 ∧ lack V D = 5/32 ∧
      ∃ i ∈ U, lack (V.erase i) (face₁ i (V.erase i) D) = 1/16) := by
  obtain ⟨k,b,u,x⟩ := w.count
  by_cases a : #(V \ U) = 3
  · rw [case_three w b x a] at x
    norm_num at x
    exact .inl ⟨a,by linarith only [x]⟩
  have l : #(V \ U) ≤ 2 := by have := w.few_fixed;omega
  obtain ⟨c,t,i,h,g⟩ := residual_case (w.support.cut w.cut) w.units.1 l b u (w.scaled x)
    (w.budget x) (w.side x)
  rw [w.scaled_up h] at g
  rw [t] at x
  norm_num at x
  refine .inr ⟨c,by linarith only [x],i,h,?_⟩
  rw [(sections w.cut.fit (w.support.sub h)).2]
  linarith only [g]


end Frankl.PairFinite
