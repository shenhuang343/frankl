module

public import Frankl.PairExtract

/-!
# A classification of the projections that can attain the maximum
-/

@[expose] public section
namespace Frankl.PairMorphology
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma Model.closed (m : Model V A) : Joined A := by
  obtain ⟨i,_,J,_,_,E,d,_,_,rfl⟩ := m
  exact gate_closed _ _ _ d

lemma Model.fit (m : Model V A) : A ⊆ V.powerset := by
  obtain ⟨i,h,J,_,_,E,d,_,_,rfl⟩ := m
  have z := stack_fit i (touch_cut (V.erase i) J).fit d.fit
  rw [insert_erase h] at z
  exact z

theorem Model.fails [Infinite α] (m : Model V A) (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) :
    ¬FC (insert p (insert q V)) (together p q A) := by
  obtain ⟨i,h,J,j,g,E,d,_,t,rfl⟩ := m
  have v := gate_failure (p:=p) (q:=q)
    (by rwa [insert_erase h]) (by rwa [insert_erase h]) pq (notMem_erase i V) j g d t
  rwa [insert_erase h] at v

lemma gate_count (h : i ∈ V) (j : J ⊆ V.erase i) (g : #J = 2) (d : Cut (V.erase i) E)
    (b : #((V.erase i).powerset \ E) = first #(V.erase i)) :
    #(gate i (V.erase i) J E) = peak #V := by
  have a := gate_size (notMem_erase i V) j d
  rw [card_sdiff_of_subset j,g] at a
  have c := card_sdiff_add_card_eq_card d.fit
  rw [card_powerset,b] at c
  have x : 2 ≤ #(V.erase i) := g ▸ card_le_card j
  have e : 2^#(V.erase i) = 2^(#(V.erase i)-2)*4 := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_add,Nat.sub_add_cancel x]
  have v := PairSharp.recurrence x
  rw [card_erase_add_one h] at v
  rw [v]
  omega

theorem Model.cardinality (m : Model V A) : #A = peak #V := by
  obtain ⟨i,h,J,j,g,E,d,b,_,rfl⟩ := m
  exact gate_count h j g d b

theorem characterization [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : A ⊆ V.powerset) (n : 10 ≤ #V) :
    #A = peak #V ∧ ¬FC (insert p (insert q V)) (together p q A) ↔ Model V A := by
  refine ⟨fun h => model_of_failure op oq pq a n ?_ h.2,fun m => ⟨m.cardinality,m.fails op oq pq⟩⟩
  rw [AtLeast,h.1,PairSharp.maximum]

theorem projects (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (n : 10 ≤ #V)
    (e : #(top p q V (unions P)) = peak #V) (fail : ¬FC (insert p (insert q V)) P) :
    Model V (top p q V (unions P)) := by
  apply model_of_failure op oq pq _ n
  · rw [AtLeast,e,PairSharp.maximum]
  · intro a
    apply fail
    apply from_unions
    apply subfamily a Subset.rfl
    intro X x
    obtain ⟨Y,y,rfl⟩ := together_mem.mp x
    exact (top_iff.mp y).2
  exact fun _ x => mem_powerset.mpr (top_iff.mp x).1


end Frankl.PairMorphology
