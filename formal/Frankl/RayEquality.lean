module

public import Frankl.BaseOptimum

/-!
# The ninefold row count is achievable with two fresh columns
-/

@[expose] public section
namespace Frankl.SharpRay
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC UniversalFC RepeatedBlocks

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {e : Fin 6 ↪ α}

attribute [local irreducible] six

lemma old_mark (d : Disjoint (points e) (supportOf C)) (p : Blocks C) (t : Fin 6) :
    bias (build e C) (e t) = 2^#C*bias six t := by
  have m : e t ∈ points e := mem_map.mpr ⟨_,mem_univ _,rfl⟩
  rw [build,box_bias d (rename_fit ..) (all_fit _) m,rename_bias,p.size]
  push_cast
  rfl

lemma other_mark (d : Disjoint (points e) (supportOf C)) (p : Blocks C)
    (v : i ∈ supportOf C) : bias (build e C) i = 0 := by
  rw [build,box_bias_right d (rename_fit ..) (all_fit _) v,p.zero v,mul_zero]

theorem build_exact (d : Disjoint (points e) (supportOf C)) (p : Blocks C) :
    ExactRay e C (build e C) := by
  obtain ⟨a,b,c,f⟩ := six_bias
  refine ⟨build_closed e C,internal_exact e d,?_,?_,?_⟩
  · rw [old_mark d p,a,pow_succ]
  · rw [old_mark d p,b,mul_zero]
  intro l t
  rw [auxiliary,support_insert] at t
  rcases mem_union.mp t with t|t
  · rcases mem_insert.mp t with v|v
    · rw [v,old_mark d p,c,mul_zero]
    rw [mem_singleton.mp v,old_mark d p,f,mul_zero]
  exact other_mark d p t

lemma extra_labels (d : Disjoint (points e) (supportOf C)) :
    Disjoint (labels e) (board (auxiliary e C) (e 0) (e 1)) := by
  rw [board_eq]
  rw [labels_all] at d
  exact disjoint_union_right.mpr ⟨labels_sep e,(disjoint_union_left.mp d).2⟩

theorem ninefold (d : Disjoint (points e) (supportOf C)) (p : Blocks C) :
    ∃ H, ExactRay e C H ∧ #H = 9*#(baseUnion e C) ∧
      #(outside H (board (auxiliary e C) (e 0) (e 1))) ≤ 2 := by
  refine ⟨build e C,build_exact d p,?_,?_⟩
  · rw [build_size e d p,base_size d p]
    ring
  have g : outside (build e C) (board (auxiliary e C) (e 0) (e 1)) ⊆ labels e := by
    intro l x
    obtain ⟨y,z⟩ := mem_sdiff.mp x
    obtain ⟨X,u,f⟩ := support_mem.mp y
    exact (mem_union.mp (mem_powerset.mp (build_fit e C u) f)).resolve_left z
  exact (card_le_card g).trans_eq (labels_card _)


end Frankl.SharpRay
