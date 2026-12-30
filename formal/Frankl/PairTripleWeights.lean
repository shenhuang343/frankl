module

public import Frankl.PairTouch

/-!
# Every transversal of size three forces three equal weights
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

structure Triple (V J : Finset α) (A : CubeFamily α) : Prop where
  marks : J ⊆ V
  card : #J = 3
  hits : A ⊆ touch V J

lemma Dual.forced_sum (v : Dual V A f m) (g : Triple V J A) :
    ∑ i ∈ J, f i = m := by
  have a := v.principal g.hits (touch_cut ..)
  rw [touch_level g.marks,touch_cash g.marks,g.card] at a
  have b := sum_le_sum fun i hi => v.third (g.marks hi)
  rw [← mul_sum,sum_const,g.card] at b
  norm_num at a b
  linarith only [a,b]

lemma Dual.forced_each (v : Dual V A f m) (g : Triple V J A) (hi : i ∈ J) :
    3*f i = m := by
  have e : (∑ j ∈ J, 3*f j) = ∑ _ ∈ J, m := by
    rw [← mul_sum,v.forced_sum g,sum_const,g.card]
    norm_num
  exact (sum_eq_sum_iff_of_le (fun j hj => v.third (g.marks hj))).mp e i hi

lemma Triple.outside (g : Triple V J A) (h : i ∉ J) :
    face₁ i (V.erase i) A ⊆ touch (V.erase i) J := by
  intro X x
  obtain ⟨a,b⟩ := mem_face₁.mp x
  obtain ⟨_,j,u,t⟩ := touch_iff.mp (g.hits b)
  refine touch_iff.mpr ⟨a,j,u,(mem_insert.mp t).resolve_left ?_⟩
  exact fun e => h (e ▸ u)

lemma Dual.forced_other (v : Dual V A f m) (g : Triple V J A)
    (hi : i ∈ V) (h : i ∉ J) : 25*f i ≤ 8*m := by
  have u : J ⊆ V.erase i := subset_erase.mpr ⟨g.marks,h⟩
  have b := v.side hi (g.outside h) (touch_cut ..)
  rw [touch_level u,touch_cash u,v.forced_sum g,g.card] at b
  norm_num at b
  linarith only [b]

theorem Dual.forced_face (v : Dual V A f m) (g : Triple V J A) (hi : i ∈ J)
    (a : face₁ i (V.erase i) A ⊆ D) (d : Cut (V.erase i) D) :
    4*m*(1-QuarterFC.level (V.erase i) D) ≤ 3*cash (V.erase i) D f := by
  have h := v.forced_each g hi
  have e := congrArg (fun t => QuarterFC.level (V.erase i) D*t) h
  linarith only [v.side (g.marks hi) a d,h,e]

end Frankl.PairCore
