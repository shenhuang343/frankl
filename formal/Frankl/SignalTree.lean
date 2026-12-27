module
public import Frankl.SignalHistory

/-!
# A finite theorem with no entropy hypotheses

The induction uses both potentials on sets of available outputs, and
the actual mass of each input cell. The coordinate tests need not be
distinct. The current cell and the remaining tests must identify an
input, including its label.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalTree
open Real SignalMean SignalSplit SignalCap SignalHistory SignalRoot
open scoped Classical

variable {A B Ω C : Type} [Fintype A]
variable {μ : A → ℝ} {J : A → A → Ω} {label : A → B}
    {b : C → A → Bool} {c : C → Ω → Bool} {t k d q δ : ℝ}

structure Tests (μ : A → ℝ) (J : A → A → Ω) (label : A → B) (b : C → A → Bool)
    (c : C → Ω → Bool) (M : C → B → ℝ) (q δ : ℝ) : Prop where
  union : ∀ i, Compatible J (b i) (c i)
  mean : ∀ i, q ≤ E μ (fun a => miss (b i a))
  mass : ∀ i, δ ≤ E μ (fun a => M i (label a))
  binary : ∀ i l, M i l = 0 ∨ M i l = 1
  sure : ∀ i a, 0 < μ a → M i (label a) = 1 → b i a = true

variable {M : C → B → ℝ}

private lemma assemble {T U V U' V' m H H' e d a z : ℝ} (hd : 0 ≤ d)
    (prev : T*(m-H') ≤ U'+d*V') (more : H' = H+e)
    (iid : U'+a ≤ U) (dep : V'+z ≤ V) (step : T*e ≤ a+d*z) :
    T*(m-H) ≤ U+d*V := by
  linarith only [prev,congrArg (fun v => T*v) more, iid, mul_le_mul_of_nonneg_left dep hd,step]

theorem induction_bound (p : Parameters t k d) (P : Law μ)
    (g : Tests μ J label b c M q δ) (cs : List C)
    {I S : Type} [Fintype I] [Fintype S] {f : A → I}
    {F : I → I → Finset Ω} {u : S → I → ℝ} {v : S → ℝ}
    (a : Data (push μ f) v u) (h : Contains μ f J F)
    (l : I → B) (lab : ∀ r, l (f r) = label r)
    (pres : ∀ s (y : B → ℝ), E (u s) (fun i => y (l i)) = E μ (fun r => y (label r)))
    (inj : ∀ r s, f r = f s → (∀ i ∈ cs, b i r = b i s) → r = s) :
    (2*q+2*d*δ)*(Information.entropy μ - Information.entropy (push μ f)) ≤
      pair (push μ f) (cap F) + d*value v u F := by
  have hd : 0 ≤ d := by linarith only [p.min_d]
  induction cs generalizing I S with
  | nil =>
    have eq : Function.Injective f := fun r s eq => inj r s eq (by simp)
    rw [entropy_injective μ eq,sub_self,mul_zero]
    exact add_nonneg (pair_nonneg (law P f) (fun _ _ => size_nonneg _))
      (mul_nonneg hd (SignalMean.nonneg a.sign fun s =>
        pair_nonneg (a.arms s) (fun _ _ => size_nonneg _)))
  | cons i cs ih =>
    let x := forecast μ f (b i)
    let y (j : I) := M i (l j)
    have mark (j : I) : y j=0 ∨ y j=1 ∧ x j=1 := by
      rcases g.binary i (l j) with z|z
      · exact Or.inl z
      refine Or.inr ⟨z,flagged P ?_⟩
      intro r eq pr
      apply g.sure i r pr
      rw [←lab r,eq]
      exact z
    have freq : q ≤ E (push μ f) x := by
      unfold x; rw [SignalSplit.mean P]; exact g.mean i
    have ms (s : S) : δ ≤ E (u s) y := by
      unfold y; rw [pres]; exact g.mass i
    have gain := threshold p (law P f) a.sign a.arms a.mean
      (interval P f (b i)) mark freq ms
    have D := a.refine p (interval P f (b i))
    rw [refine_eq P] at D
    have more : Information.entropy (push μ (refineBy f (b i))) =
        Information.entropy (push μ f) + E (push μ f) (bitH x) := by
      rw [← refine_eq P]; exact chain _ _
    have prev := ih D (SignalCap.step h (g.union i)) (fun j => l j.1)
      lab (fun s y => by rw [labels]; exact pres s.1 y)
      (by
        intro r s eq tags
        apply inj r s (congrArg Prod.fst eq)
        intro j hj
        rcases List.mem_cons.mp hj with eq'|rest
        · subst j; exact congrArg Prod.snd eq
        · exact tags j rest)
    exact assemble hd prev more (independent_drop P h (g.union i))
      (shared_drop p P a h (g.union i)) gain

theorem bound [Fintype Ω] [Fintype B] [Fintype C]
    (p : Parameters t k d) (P : Law μ) (g : Tests μ J label b c M q δ)
    (inj : ∀ r s, label r = label s → (∀ i, b i r = b i s) → r = s) :
    (2*q+2*d*δ)*(Information.entropy μ - Information.entropy (push μ label)) ≤
      (1+d)*log (Fintype.card Ω) := by
  let w := push μ label
  let v : Unit → ℝ := fun _ => 1
  let u : Unit → B → ℝ := fun _ => w
  let F : B → B → Finset Ω := fun _ _ => Finset.univ
  have W := law P label
  have a : Data w v u := by
    refine ⟨⟨fun _ => zero_le_one,by simp [v]⟩,fun _ => zero_lt_one,fun _ => W,?_⟩
    intro i; simp [E,u,v]
  have h : Contains μ label J F := fun _ _ _ _ => Finset.mem_univ _
  have c1 : pair w (cap F) = log (Fintype.card Ω) := by
    unfold pair cap F size
    simp only [Finset.card_univ,SignalMean.const (show Law w from W)]
  have c2 : value v u F = log (Fintype.card Ω) := by
    unfold value u
    simp only [c1,SignalMean.const a.sign]
  have t1 := induction_bound p P g Finset.univ.toList a h id (fun _ => rfl)
    (fun _ y => formula μ label y)
    (fun r s e test => inj r s e (fun i => test i (by simp)))
  rw [c2] at t1
  unfold w at c1
  rw [c1] at t1
  linarith only [t1]

end Frankl.SignalTree
