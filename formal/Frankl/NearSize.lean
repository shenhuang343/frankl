module

public import Frankl.NearEvaluate

/-!
# Using any available exterior column set
-/

@[expose] public section
namespace Frankl.NearOverlap
open Finset LocalWeights StopEvents SignedFC RepeatedBlocks TwoTriples

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 4 ↪ α} {B L : Cells} {T D : Row} {k : ℕ} {p q : Fin 4} {n : ℕ}
variable {I : Plan n} {a b : Entry n} {f : Fin n ↪ α} {N : ℕ}

omit [DecidableEq α] in
lemma fresh_embedding [Infinite α] (e : Fin 4 ↪ α) (n : ℕ) :
    ∃ f : Fin n ↪ α, Disjoint (points f) (points e) := by
  classical
  obtain ⟨V,h,c⟩ := Infinite.exists_superset_card_eq (points e) (#(points e)+n) (by omega)
  have d : #(V \ points e) = n := by rw [card_sdiff_of_subset h,c];omega
  let a := (Finset.equivFinOfCardEq d).symm
  let f := a.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f,disjoint_left.mpr fun i v w => ?_⟩
  obtain ⟨j,_,rfl⟩ := mem_map.mp v
  exact (mem_sdiff.mp (a j).property).2 w

def Feasible (e : Fin 4 ↪ α) (n N : ℕ) :=
  ∃ H, Joined H ∧ OnlyTwo e H ∧ (∀ i, 2*#(H.filter (e i ∈ ·)) < #H) ∧
    #(outside e H) ≤ n ∧ #H ≤ N

theorem Example.feasible [Infinite α] (r : Example I N) (e : Fin 4 ↪ α) :
    Feasible e n N := by
  obtain ⟨f,d⟩ := fresh_embedding e n
  refine ⟨_,r.closed e f,r.triples e f,?_,fits_outside I e f,(r.size d).le⟩
  intro i
  have s := r.half d i
  rw [r.size d]
  omega

lemma eight_feasible [Infinite α] (e : Fin 4 ↪ α) : Feasible e 8 137 := by
  obtain ⟨H,c,s,v,z,b⟩ := sharp_example e
  exact ⟨H,c,s,fun i => by rw [b,v];decide,z.le,v.le⟩

lemma Feasible.increase {a b : ℕ} (w : Feasible e n N) (x : n ≤ a) (y : N ≤ b) :
    Feasible e a b := by
  obtain ⟨H,c,s,d,r,u⟩ := w
  exact ⟨H,c,s,d,r.trans x,u.trans y⟩


end Frankl.NearOverlap
