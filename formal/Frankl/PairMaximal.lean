module

public import Frankl.PairAuxiliary

/-!
# The greatest vector satisfying all auxiliary inequalities
-/

@[expose] public section
namespace Frankl.PairOpt
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

structure Greatest (V : Finset α) (A : CubeFamily α) (f : α → ℝ) : Prop where
  good : Feasible V A f
  largest : ∀ g, Feasible V A g → ∀ i ∈ V, g i ≤ f i

theorem greatest_capped (e : Capped V A (1/3)) : ∃ f, Greatest V A f := by
  let values (i : α) : Set ℝ := {x | ∃ g, Feasible V A g ∧ x = g i}
  let f (i : α) := sSup (values i)
  have n (i : α) : (values i).Nonempty := ⟨_,_,start_feasible e,rfl⟩
  have u (i) (hi : i ∈ V) : BddAbove (values i) := by
    refine ⟨25,?_⟩
    rintro _ ⟨g,v,rfl⟩
    exact v.max hi
  have upper (g : α → ℝ) (v : Feasible V A g) (i) (hi : i ∈ V) : g i ≤ f i :=
    le_csSup (u i hi) (show g i ∈ values i from ⟨g,v,rfl⟩)
  refine ⟨f,?_,upper⟩
  intro i hi D d
  rw [mul_comm,← le_div_iff₀ d.denom]
  apply csSup_le (n i)
  rintro _ ⟨g,v,rfl⟩
  rw [le_div_iff₀ d.denom,mul_comm]
  exact (v i hi D d).trans (add_le_add_right (cash_mono d.cut fun j hj =>
    upper g v j (mem_of_mem_erase hj)) _)

theorem greatest_exists (e : Enough V A) : ∃ f, Greatest V A f :=
  greatest_capped e.third

lemma Greatest.floor (w : Greatest V A f) (l : Capped V A b) (a : FloorBound b L) :
    ∀ i ∈ V, L ≤ f i := w.largest _ (constant_ok l a)

lemma Greatest.start (w : Greatest V A f) (e : Enough V A) :
    ∀ i ∈ V, 75/4 ≤ f i := w.floor e.third start_floor

lemma Greatest.upper (w : Greatest V A f) (hi : i ∈ V) : f i ≤ 25 :=
  w.good.max hi

lemma Greatest.raise (w : Greatest V A f) (hi : i ∈ V)
    (r : ∀ D, Side V A i D →
      (3+lack (V.erase i) D)*x ≤ 75*(1-lack (V.erase i) D)+cash (V.erase i) D f) :
    x ≤ f i := by
  by_contra! h
  let g := Function.update f i x
  have ge (j) : f j ≤ g j := by
    by_cases a : j = i
    · subst j
      simpa [g] using h.le
    simp [g,a]
  have u : Feasible V A g := by
    intro j hj D d
    apply le_trans _ (add_le_add_right (cash_mono d.cut fun k _ => ge k) _)
    by_cases a : j = i
    · subst j
      simpa [g] using r D d
    simpa [g,a] using w.good j hj D d
  have m := w.largest g u i hi
  simp only [g,Function.update_self] at m
  exact h.not_ge m


end Frankl.PairOpt
