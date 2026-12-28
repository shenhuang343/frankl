module

public import Frankl.Intake

/-!
# Quadratic shortfall and a cut at a minimum
-/

@[expose] public section
namespace Frankl.SinkFlow
open Finset

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ] {U V : Finset β} {A : Finset γ}
  {s t : γ → β} {x y : β} {e : γ} {q f : γ → ℝ} {b : β → ℝ} {r : ℝ}


noncomputable def energy (U : Finset β) (b g : β → ℝ) :=
  ∑ x ∈ U, (max (b x-g x) 0)^2

variable {g k : β → ℝ}

omit [DecidableEq γ] in
lemma improves (hx : x ∈ U) (low : g x < b x)
    (high : y ∈ U → b y ≤ g y)
    (p : 0 < r) (u : r < b x-g x)
    (rule : ∀ z, k z = g z+(if x = z then r else 0)-(if y = z then r else 0)) :
    energy U b k < energy U b g := by
  have d : y ≠ x := by
    intro w
    subst y
    exact low.not_ge (high hx)
  have top : (max (b x-k x) 0)^2+r^2 < (max (b x-g x) 0)^2 := by
    rw [rule,ite_eq_left_iff.mpr (fun q => False.elim (q rfl)),ite_eq_right d,
      sub_zero,max_eq_left (by linarith only [u]),max_eq_left (by linarith only [low])]
    nlinarith only [mul_pos p (sub_pos.mpr u)]
  have h : ∑ z ∈ U.erase x, (max (b z-k z) 0)^2 ≤
      (∑ z ∈ U.erase x, (max (b z-g z) 0)^2)+∑ z ∈ U.erase x, if y = z then r^2 else 0 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun z hz => ?_
    have a : x ≠ z := (ne_of_mem_erase hz).symm
    rw [rule,ite_eq_right a,add_zero]
    by_cases c : y = z
    · subst z
      have b1 := high (mem_of_mem_erase hz)
      rw [ite_eq_left_iff.mpr (fun q => False.elim (q rfl)),ite_eq_left_iff.mpr
        (fun q => False.elim (q rfl)),max_eq_right (sub_nonpos.mpr b1),zero_pow (by decide : 2 ≠ 0),zero_add]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [b1]) p.le) _
    simp [c]
  have w : (∑ z ∈ U.erase x, if y = z then r^2 else 0) ≤ r^2 := by
    simp only [sum_ite_eq]
    split <;> [exact le_rfl;exact sq_nonneg _]
  rw [energy,energy,← add_sum_erase _ _ hx,← add_sum_erase U _ hx]
  linarith only [top,h,w]

omit [DecidableEq γ] in
lemma continuous_energy (A : Finset γ) (s t : γ → β) (U : Finset β) (b : β → ℝ) :
    Continuous (fun f : γ → ℝ => energy U b (net A s t f)) := by
  refine continuous_finsetSum U fun x _ =>
    ((continuous_const.sub ?_).max continuous_const).pow 2
  apply continuous_finsetSum
  intro e _
  by_cases u : t e = x <;> by_cases v : s e = x <;> simp [u,v]
  all_goals fun_prop

noncomputable def short (A : Finset γ) (s t : γ → β) (f : γ → ℝ)
    (U : Finset β) (b : β → ℝ) := U.filter fun x => net A s t f x < b x

omit [DecidableEq γ] in
lemma covered (h : x ∉ short A s t f U b) (u : x ∈ U) : b x ≤ net A s t f x :=
  le_of_not_gt fun g => h (mem_filter.mpr ⟨u,g⟩)

def Optimal (A : Finset γ) (s t : γ → β) (q : γ → ℝ) (U : Finset β) (b : β → ℝ)
    (f : γ → ℝ) := ∀ g ∈ Set.Icc 0 q, energy U b (net A s t f) ≤ energy U b (net A s t g)

theorem saturated (a : f ∈ Set.Icc 0 q) (m : Optimal A s t q U b f)
    (e : γ) (h : e ∈ A) (hs : s e ∉ short A s t f U b) (ht : t e ∈ short A s t f U b) :
    f e = q e := by
  refine le_antisymm (a.2 e) (le_of_not_gt fun d => ?_)
  obtain ⟨u,v⟩ := mem_filter.mp ht
  obtain ⟨r,p,l⟩ := exists_between (lt_min (sub_pos.mpr v) (sub_pos.mpr d))
  have g : adjust f e r ∈ Set.Icc 0 q := adjust_valid a
    (add_nonneg (a.1 e) p.le) (by linarith only [(lt_min_iff.mp l).2])
  exact (improves u v (covered hs) p (lt_min_iff.mp l).1
    (k:=net A s t (adjust f e r)) (net_adjust h)).not_ge (m _ g)

theorem empty (a : f ∈ Set.Icc 0 q) (m : Optimal A s t q U b f)
    (e : γ) (h : e ∈ A) (hs : s e ∈ short A s t f U b) (ht : t e ∉ short A s t f U b) :
    f e = 0 := by
  refine le_antisymm (le_of_not_gt fun d => ?_) (a.1 e)
  obtain ⟨u,v⟩ := mem_filter.mp hs
  obtain ⟨r,p,l⟩ := exists_between (lt_min (sub_pos.mpr v) d)
  have g : adjust f e (-r) ∈ Set.Icc 0 q := adjust_valid a
    (by linarith only [(lt_min_iff.mp l).2]) (by linarith only [p,show f e ≤ q e from a.2 e])
  refine (improves u v (covered ht) p (lt_min_iff.mp l).1
    (k:=net A s t (adjust f e (-r))) ?_).not_ge (m _ g)
  intro z
  rw [net_adjust h]
  split_ifs <;> ring


/-- Intake is required only on U. Capacity is available on the given
arcs, and vertices outside U can supply arbitrary amounts. -/
theorem feasible (p : 0 ≤ q) : Meets A s t q U b ↔
    ∀ V ⊆ U, ∑ x ∈ V, b x ≤ capacity A s t q V := by
  refine ⟨fun h _ d => cut_bound h d,fun c => ?_⟩
  obtain ⟨f,a,h⟩ := (isCompact_Icc (a:=(0:γ → ℝ)) (b:=q)).exists_isMinOn
    ⟨0,le_rfl,p⟩ (continuous_energy A s t U b).continuousOn
  have m : Optimal A s t q U b f := fun _ u => h u
  refine ⟨f,a,fun x hx => ?_⟩
  by_contra! v
  have z : (short A s t f U b).Nonempty := ⟨x,mem_filter.mpr ⟨hx,v⟩⟩
  have d := c (short A s t f U b) (filter_subset ..)
  rw [← exact_cut (saturated a m) (empty a m)] at d
  exact (sum_lt_sum_of_nonempty z (fun y hy => (mem_filter.mp hy).2)).not_ge d

end Frankl.SinkFlow
