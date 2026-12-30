module

public import Frankl.PairRecipe

/-!
# Transferring the reduced tests to all faces
-/

@[expose] public section
namespace Frankl.PairLimit
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}

theorem Recipe.marked (w : Recipe V A f) (o : i ∉ V) (e : f i = 270)
    (y : Cut (insert i V) D) (l : A ⊆ face₁ i V D) :
    270*(1-QuarterFC.level (insert i V) D) ≤ cash (insert i V) D f := by
  obtain ⟨a,b⟩ := y.decompose o f
  rw [e] at b
  linarith only [a,b,w.principal l y.high,
    sum_positive y.low w.minimum]


theorem lift_costs (a : Cut V A) (b : Cut V B) (c : Cut V C) (e : Cut V D)
    (l : A ⊆ B) (r : A ⊆ C) (p : B ⊆ D) (q : C ⊆ D)
    (g : 1-QuarterFC.level V D ≤ 1/3)
    (j : (3+(1-QuarterFC.level V D))*w ≤ 540*(1-(1-QuarterFC.level V D))+cash V D f)
    (v : 135 ≤ w) (v' : w ≤ 180)
    (y : ∀ i ∈ V, 135 ≤ f i) :
    w*(4-QuarterFC.level V A-QuarterFC.level V B-QuarterFC.level V C-QuarterFC.level V D)
      ≤ 540*(QuarterFC.level V D-QuarterFC.level V A) + cash V A f + cash V B f +
        cash V C f + cash V D f := by
  have pos := (level_between a.fit).1
  have m := level_mono V l
  have n := level_mono V r
  have x := level_mono V p
  have z := level_mono V q
  have a₀ := lower_sum a y
  have a₁ := lower_sum b y
  have a₂ := lower_sum c y
  have a₃ := lower_sum e y
  have u := sub_nonneg.mpr (level_between e.fit).2
  rcases le_total (QuarterFC.level V A) (1/2) with h|h
  · have t := low_case pos m n h v a.profile
    linarith only [t,j,a₀,sum_positive b y,sum_positive c y]
  have t := high_case h m n (by rw [sub_sub_cancel];exact x)
    (by rw [sub_sub_cancel];exact z) u g v v'
    a.profile b.profile c.profile e.profile
  linarith only [t,a₀,a₁,a₂,a₃]

theorem lift_sections (op : p ∉ insert q V) (oq : q ∉ V) (ep : f p = 270) (eq : f q = 270)
    (y : Cut (insert p (insert q V)) D) (l : ∀ i ∈ V, 135 ≤ f i)
    (a : 1-QuarterFC.level V (top p q V D) ≤ 1/3)
    (b : (3+(1-QuarterFC.level V (top p q V D)))*w ≤
      540*(1-(1-QuarterFC.level V (top p q V D)))+cash V (top p q V D) f)
    (c : 135 ≤ w) (t : w ≤ 180) :
    w*(1-QuarterFC.level (insert p (insert q V)) D) ≤ cash (insert p (insert q V)) D f := by
  have z := lift_costs y.low.low y.low.high y.high.low y.high.high
    y.low.included (low_face_mono V y.included) (nested_high q V y.included)
    y.high.included a b c t l
  obtain ⟨u,v⟩ := y.decompose op f
  obtain ⟨s,t⟩ := y.low.decompose oq f
  obtain ⟨x,r⟩ := y.high.decompose oq f
  rw [ep] at v
  rw [eq] at t r
  linarith only [z,v,t,r,u,s,x,congrArg (w * ·) u,congrArg (w * ·) s,congrArg (w * ·) x]

theorem Recipe.auxiliary (h : Recipe V A f) (hi : i ∈ V)
    (op : p ∉ insert q V) (oq : q ∉ V) (ep : f p = 270) (eq : f q = 270)
    (y : Cut (insert p (insert q (V.erase i))) D)
    (l : face₁ i (V.erase i) A ⊆ top p q (V.erase i) D) :
    f i*(1-QuarterFC.level (insert p (insert q (V.erase i))) D) ≤
      cash (insert p (insert q (V.erase i))) D f := by
  obtain ⟨a,b⟩ := h.other hi l y.high.high
  exact lift_sections (fun x => op (insert_subset_insert _ (erase_subset i V) x))
    (fun x => oq (mem_of_mem_erase x)) ep eq y
    (fun j x => h.minimum j (mem_of_mem_erase x)) a b (h.minimum i hi) (h.maximum i hi)

end Frankl.PairLimit
