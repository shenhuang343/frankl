module

public import Frankl.PairAssigned

/-!
# The common vector covers every auxiliary inequality
-/

@[expose] public section
namespace Frankl.PairClosure
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

lemma Large.accept (q : Large V A f) (hi : i ∈ V)
    (l : face₁ i (V.erase i) A ⊆ D) (d : Cut (V.erase i) D) :
    let t := 1-QuarterFC.level (V.erase i) D
    t ≤ 1/3 ∧ (3+t)*normal (missed V A i) (missingLow V A i)
      ≤ 540*(1-t)+cash (V.erase i) D f := by
  let t := 1-QuarterFC.level (V.erase i) D
  have a : 0 ≤ t := sub_nonneg.mpr (level_between d.fit).2
  have b : t ≤ missed V A i := sub_le_sub_left (level_mono _ l) _
  have c := q.limit i hi
  have e := b.trans c
  have w : 0 ≤ 3+t := by linarith only [a]
  have u := lower_sum d (L:=164) (f:=f) (fun j hj => q.ordinary j (mem_of_mem_erase hj))
  refine ⟨by linarith only [e],?_⟩
  rw [normal,mul_max_of_nonneg _ _ w,max_le_iff]
  refine ⟨(base_ok d.profile a b c).trans (add_le_add_right u _),?_⟩
  rcases le_total (missingLow V A i+t) (79/128-2*(39/250)) with m|m
  · exact (normal_clip d.profile a e m).trans (add_le_add_right u _)
  have h (j) (hj : j ∈ V.erase i) : 675/4 ≤ f j := by
    apply q.better j (mem_of_mem_erase hj)
    linarith only [combined_count q.toMany hi d l hj,m]
  have z : missingLow V A i+t ≤ 79/256 := by linarith only [q.parts hi,b]
  exact (raised_clip d.profile a e z).trans (add_le_add_right (lower_sum d h) _)

lemma Large.close_accept (q : Large V A f) (r : Capped V A (41/256))
    (g : ∀ j ∈ V, 169 ≤ f j) (hi : i ∈ V)
    (l : face₁ i (V.erase i) A ⊆ D) (d : Cut (V.erase i) D) :
    let t := 1-QuarterFC.level (V.erase i) D
    t ≤ 1/3 ∧ (3+t)*close (missed V A i) (missingLow V A i)
      ≤ 540*(1-t)+cash (V.erase i) D f := by
  let t := 1-QuarterFC.level (V.erase i) D
  have a : 0 ≤ t := sub_nonneg.mpr (level_between d.fit).2
  have b : t ≤ missed V A i := sub_le_sub_left (level_mono _ l) _
  have c := b.trans (r i hi)
  have w : 0 ≤ 3+t := by linarith only [a]
  have u := lower_sum d (L:=169) (f:=f) (fun j hj => g j (mem_of_mem_erase hj))
  obtain ⟨m,n⟩ := q.accept hi l d
  refine ⟨m,?_⟩
  rw [close,mul_max_of_nonneg _ _ w,mul_max_of_nonneg _ _ w,max_le_iff,max_le_iff]
  refine ⟨n,(floor_close d.profile c).trans (add_le_add_right u _),?_⟩
  apply le_trans _ ((affine_close d.profile a c).trans (add_le_add_right u _))
  exact mul_le_mul_of_nonneg_left (by linarith only [b]) w

end Frankl.PairClosure
