module

public import Frankl.PairPivot

/-!
# One strict test classifies every family of the extremal form
-/

@[expose] public section
namespace Frankl.PairUnique
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma Layout.exact_size (c : Layout V A i J E) : #A = peak #V := by
  rw [c.form]
  exact gate_count c.mem c.coords c.two c.cut c.size

lemma Layout.fit (c : Layout V A i J E) : A ⊆ V.powerset := by
  have g := stack_fit i (touch_cut _ J).fit c.cut.fit
  rw [insert_erase c.mem] at g
  rw [c.form]
  exact g

theorem Layout.unique_test (c : Layout V A i J E) (n : 5 ≤ #V) :
    Model V A ↔ charge (V.erase i) J E < 100*lack (V.erase i) E := by
  refine ⟨?_,fun t => ⟨i,c.mem,J,c.coords,c.two,E,c.cut,c.size,t,c.form⟩⟩
  rintro ⟨j,h,S,g,b,G,k,u,t,y⟩
  have e : Layout V A j S G := ⟨h,g,b,k,u,y⟩
  obtain ⟨rfl,rfl,rfl⟩ := c.unique e n
  exact t

theorem Layout.test [Infinite α] (c : Layout V A i J E) (n : 10 ≤ #V)
    (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) :
    ¬FC (insert p (insert q V)) (together p q A) ↔
      charge (V.erase i) J E < 100*lack (V.erase i) E := by
  rw [← c.unique_test (by omega),← characterization op oq pq c.fit n]
  exact ⟨fun f => ⟨c.exact_size,f⟩,And.right⟩

theorem Layout.complete [Infinite α] (c : Layout V A i J E) (n : 10 ≤ #V)
    (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) :
    FC (insert p (insert q V)) (together p q A) ↔
      100*lack (V.erase i) E ≤ charge (V.erase i) J E := by
  rw [← not_lt,← c.test n op oq pq,not_not]


end Frankl.PairUnique
