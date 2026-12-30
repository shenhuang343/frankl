module

public import Frankl.PairTripleWeights

/-!
# A weighted boundary obstruction at one of three transversal marks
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

noncomputable def bonusSum (V J : Finset α) (D : CubeFamily α) :=
  ∑ i ∈ J, QuarterFC.direction V D i

noncomputable def charge (V J : Finset α) (D : CubeFamily α) :=
  24*rim V D + bonusSum V J D

lemma Dual.forced_upper (v : Dual (insert i V) A f m) (g : Triple (insert i V) (insert i J) A)
    (o : i ∉ V) (j : J ⊆ V) (d : Cut V D) :
    75*cash V D f ≤ m*charge V J D := by
  have e : bonusSum V J D =
      ∑ k ∈ V, if k ∈ J then QuarterFC.direction V D k else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr j]
    rfl
  rw [charge,e,← entries,cash,dot,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun k hk => ?_
  have p := positive d.fit d.rises hk
  split
  next b =>
    have c := v.forced_each g (mem_insert_of_mem b)
    linarith only [mul_le_mul_of_nonneg_left c.le p]
  next b =>
    have nk : k ∉ insert i J := by
      exact fun h => (mem_insert.mp h).elim (fun z => o (z ▸ hk)) b
    linarith only [mul_le_mul_of_nonneg_left (v.forced_other g (mem_insert_of_mem hk) nk) p]

theorem Dual.needed (v : Dual (insert i V) A f m) (g : Triple (insert i V) (insert i J) A)
    (o : i ∉ V) (j : J ⊆ V) (a : face₁ i V A ⊆ D) (d : Cut V D) :
    100*(1-QuarterFC.level V D) ≤ charge V J D := by
  have h := v.forced_face g (mem_insert_self ..) (D:=D)
    (by rwa [erase_insert o]) (by rwa [erase_insert o])
  rw [erase_insert o] at h
  apply le_of_mul_le_mul_left _ v.mass
  linarith only [h,v.forced_upper g o j d]

theorem obstruction [Infinite α] (op : p ∉ insert i V) (oq : q ∉ insert i V) (pq : p ≠ q)
    (g : Triple (insert i V) (insert i J) A) (o : i ∉ V) (j : J ⊆ V)
    (a : face₁ i V A ⊆ D) (d : Cut V D) (n : charge V J D < 100*(1-QuarterFC.level V D)) :
    ¬FC (insert p (insert q (insert i V))) (together p q A) := by
  intro k
  obtain ⟨f,m,v⟩ := dual_of_fc op oq pq (g.hits.trans (touch_cut ..).fit) k
  exact n.not_ge (v.needed g o j a d)

end Frankl.PairCore
