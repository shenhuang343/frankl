module

public import Frankl.PairDualScale

/-!
# A necessary and sufficient test on the cube with the fixed pair removed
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

def Short (V : Finset α) (A : CubeFamily α) :=
  ∀ i ∈ V, ∀ D, face₁ i (V.erase i) A ⊆ D → Cut (V.erase i) D →
    1-QuarterFC.level (V.erase i) D ≤ 1/3

lemma short_of_missed (h : Capped V A (1/3)) : Short V A := by
  intro i hi D a _
  exact (sub_le_sub_left (level_mono _ a) _).trans (h i hi)

lemma Dual.recipe (v : Dual V A f m) (op : p ∉ V) (oq : q ∉ V) (h : Short V A) :
    Recipe V A (scaled p q f m) := by
  refine ⟨v.fit,scaled_min op oq,v.scaled_max op oq,?_,?_⟩
  · intro D a d
    exact v.scaled_principal op oq a d
  intro i hi D a d
  have t := h i hi D a d
  have j := d.profile.small t
  have g := lower_sum d (L:=135) (f:=scaled p q f m)
    (fun k hk => scaled_min op oq k (mem_of_mem_erase hk))
  have l := v.scaled_other op oq hi a d
  have z : 0 ≤ 3+(1-QuarterFC.level (V.erase i) D) := by
    linarith only [(level_between d.fit).2]
  refine ⟨t,?_⟩
  rw [scaled_at op oq hi,mul_max_of_nonneg _ _ z,max_le_iff]
  exact ⟨by linarith only [t,j,g],by linarith only [l]⟩

theorem Dual.sufficient (v : Dual V A f m) (op : p ∉ V) (oq : q ∉ V)
    (pq : p ≠ q) (h : Short V A) :
    FC (insert p (insert q V)) (together p q A) := by
  have g := v.recipe op oq h
  have z := g.face_test op oq pq (by simp [scaled]) (by simp [scaled])
    (together_fit p q v.fit) (fun X x => together_mem.mpr ⟨X,x,rfl⟩)
  have e (i) (hi : i ∈ insert p (insert q V)) : 0 < scaled p q f m i :=
    lt_of_lt_of_le (by norm_num) (price_bound g (by simp [scaled]) (by simp [scaled]) hi)
  intro H k a
  exact SingleFace.abundant (together_fit p q v.fit) (fun i hi => (e i hi).le)
    (sum_pos e (insert_nonempty ..)) z k a

theorem reduced_iff [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (a : A ⊆ V.powerset) (h : Short V A) :
    FC (insert p (insert q V)) (together p q A) ↔ ∃ f m, Dual V A f m := by
  refine ⟨dual_of_fc op oq pq a,?_⟩
  rintro ⟨f,m,v⟩
  exact v.sufficient op oq pq h

end Frankl.PairCore
