module

public import Frankl.PairDifferent

/-!
# Counting extremal prescriptions and testing the unique representation
-/

@[expose] public section
namespace Frankl.PairCounting
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

theorem examples_match [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : 5 ≤ #V) (b : #V ≤ 9) :
    A ∈ examples V ↔ A ⊆ V.powerset ∧ #A = peak #V ∧
      ¬FC (insert p (insert q V)) (together p q A) := by
  rw [examples_iff]
  constructor
  · intro m
    exact ⟨(form_model b m).fit, size_eq a b m, m.failure op oq pq⟩
  exact fun h => (middle_iff op oq pq a b h.1).mp h.2

theorem all_projects (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (a : 5 ≤ #V)
    (e : #(top p q V (unions P)) = peak #V) (fail : ¬FC (insert p (insert q V)) P) :
    Model V (top p q V (unions P)) := by
  rcases le_or_gt 10 #V with b|b
  · exact projects op oq pq b e fail
  apply form_model (by omega)
  apply PairFour.necessary op oq pq (lower_level a (by omega) _ e.ge)
  · intro h
    apply fail
    apply from_unions
    apply subfamily h Subset.rfl
    intro X x
    obtain ⟨Y,y,rfl⟩ := together_mem.mp x
    exact (top_iff.mp y).2
  exact fun _ x => mem_powerset.mpr (top_iff.mp x).1

theorem test [Infinite α] (c : Layout V A i J E) (n : 5 ≤ #V)
    (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) :
    ¬FC (insert p (insert q V)) (together p q A) ↔
      charge (V.erase i) J E < 100*lack (V.erase i) E := by
  rw [← c.unique_test n,← all_models op oq pq c.fit n]
  exact ⟨fun f => ⟨c.exact_size,f⟩,And.right⟩


end Frankl.PairCounting
