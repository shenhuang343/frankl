module

public import Frankl.PairNeeded

/-!
# Filling the rows that avoid a distinguished member of a triple
-/

@[expose] public section
namespace Frankl.PairCore
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}

def gate (i : α) (V J : Finset α) (D : CubeFamily α) :=
  stack i (touch V J) D

lemma gate_closed (i : α) (V J : Finset α) (d : Cut V D) :
    Joined (gate i V J D) :=
  joined_stack i (touch_cut ..).fit (cut_joined (touch_cut ..)) d

lemma gate_three (o : i ∉ V) (j : J ⊆ V) (c : #J = 2) (d : Cut V D) :
    Triple (insert i V) (insert i J) (gate i V J D) := by
  refine ⟨insert_subset_insert _ j,?_,?_⟩
  · rw [card_insert_of_notMem (fun h => o (j h)),c]
  intro X x
  rcases mem_union.mp x with h|h
  · obtain ⟨a,k,v,t⟩ := touch_iff.mp h
    exact touch_iff.mpr ⟨a.trans (subset_insert ..),k,mem_insert_of_mem v,t⟩
  obtain ⟨Y,y,rfl⟩ := mem_image.mp h
  exact touch_iff.mpr ⟨insert_subset_insert _ (mem_powerset.mp (d.fit y)),i,
    mem_insert_self ..,mem_insert_self ..⟩

lemma gate_high (o : i ∉ V) (J : Finset α) (d : Cut V D) :
    face₁ i V (gate i V J D) ⊆ D := by
  intro X x
  obtain ⟨r,m⟩ := mem_face₁.mp x
  rcases mem_union.mp m with h|h
  · exact False.elim (o ((touch_iff.mp h).1 (mem_insert_self ..)))
  obtain ⟨Y,y,e⟩ := mem_image.mp h
  have v := off o d.fit y
  rw [← erase_insert (fun h => o (r h)),← e,erase_insert v]
  exact y

lemma gate_level (o : i ∉ V) (j : J ⊆ V) (c : #J = 2) (d : Cut V D) :
    QuarterFC.level (insert i V) (gate i V J D) =
      7/8-(1-QuarterFC.level V D)/2 := by
  rw [gate,size_split o (touch_cut ..).fit d.fit,touch_level j,c]
  norm_num
  ring

lemma gate_size (o : i ∉ V) (j : J ⊆ V) (d : Cut V D) :
    #(gate i V J D) + 2^#(V \ J) = 2^#V + #D := by
  rw [gate,stack_size o (touch_cut ..).fit d.fit]
  have e := touch_size j
  omega

theorem gate_failure [Infinite α] (op : p ∉ insert i V) (oq : q ∉ insert i V) (pq : p ≠ q)
    (o : i ∉ V) (j : J ⊆ V) (c : #J = 2) (d : Cut V D)
    (n : charge V J D < 100*(1-QuarterFC.level V D)) :
    ¬FC (insert p (insert q (insert i V))) (together p q (gate i V J D)) :=
  obstruction op oq pq (gate_three o j c d) o j (gate_high o J d) d n

end Frankl.PairCore
