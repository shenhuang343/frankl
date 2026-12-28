module

public import Frankl.CompleteTest

/-!
# Net flows in a finite directed network with prescribed sinks
-/

@[expose] public section
namespace Frankl.SinkFlow
open Finset

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ] {U V : Finset β} {A : Finset γ}
  {s t : γ → β} {x y : β} {e : γ} {q f : γ → ℝ} {b : β → ℝ} {r : ℝ}


noncomputable def net (A : Finset γ) (s t : γ → β) (f : γ → ℝ) (x : β) :=
  ∑ e ∈ A, ((if t e = x then f e else 0) - (if s e = x then f e else 0))

noncomputable def capacity (A : Finset γ) (s t : γ → β) (q : γ → ℝ) (U : Finset β) :=
  ∑ e ∈ A, if s e ∉ U ∧ t e ∈ U then q e else 0

def Meets (A : Finset γ) (s t : γ → β) (q : γ → ℝ) (U : Finset β) (b : β → ℝ) :=
  ∃ f ∈ Set.Icc 0 q, ∀ x ∈ U, b x ≤ net A s t f x

omit [DecidableEq γ] in
lemma total (U : Finset β) : (∑ x ∈ U, net A s t f x) =
    ∑ e ∈ A, ((if t e ∈ U then f e else 0) - (if s e ∈ U then f e else 0)) := by
  unfold net
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp [sum_sub_distrib]

omit [DecidableEq γ] in
theorem cut_bound (h : Meets A s t q U b) (v : V ⊆ U) :
    ∑ x ∈ V, b x ≤ capacity A s t q V := by
  obtain ⟨f,p,a⟩ := h
  refine (sum_le_sum fun x hx => a x (v hx)).trans ?_
  rw [total,capacity]
  refine sum_le_sum fun e _ => ?_
  have u : 0 ≤ f e := p.1 e
  have w : f e ≤ q e := p.2 e
  by_cases c : s e ∈ V <;> by_cases d : t e ∈ V <;> simp [c,d,u,w]

omit [DecidableEq γ] in
lemma exact_cut (sat : ∀ e ∈ A, s e ∉ V → t e ∈ V → f e = q e)
    (zero : ∀ e ∈ A, s e ∈ V → t e ∉ V → f e = 0) :
    ∑ x ∈ V, net A s t f x = capacity A s t q V := by
  rw [total,capacity]
  refine sum_congr rfl fun e h => ?_
  by_cases c : s e ∈ V <;> by_cases d : t e ∈ V <;> simp [c,d]
  · exact zero e h c d
  exact sat e h c d

noncomputable def adjust (f : γ → ℝ) (e : γ) (r : ℝ) :=
  fun i => f i + if i = e then r else 0

lemma net_adjust (h : e ∈ A) (x : β) :
    net A s t (adjust f e r) x =
      net A s t f x + (if t e = x then r else 0) - (if s e = x then r else 0) := by
  have k : (∑ j ∈ A, if j = e then
      ((if t e = x then r else 0) - (if s e = x then r else 0)) else 0) =
      (if t e = x then r else 0) - (if s e = x then r else 0) := by simp [h]
  rw [net,net,add_sub_assoc,← k,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases d : j = e
  · subst j
    simp [adjust]
    split_ifs <;> ring
  simp [adjust,d]

lemma adjust_valid (p : f ∈ Set.Icc 0 q) (u : 0 ≤ f e+r) (v : f e+r ≤ q e) :
    adjust f e r ∈ Set.Icc 0 q := by
  constructor
  · intro i
    by_cases h : i = e
    · subst i
      simpa [adjust] using u
    simpa [adjust,h] using (p.1 i : 0 ≤ f i)
  intro i
  by_cases h : i = e
  · subst i
    simpa [adjust] using v
  simpa [adjust,h] using (p.2 i : f i ≤ q i)

end Frankl.SinkFlow
