module
public import Frankl.CommonThreshold

/-!
# Iterating the common-threshold comparison

The signal-dependent marks are set once per column. Actual forecasts
may have any bias. The price is charged separately at each prefix.
A second choice of parameters gives a square of the entropy increment.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonTree
open Real Set SignalSplit SignalMean SignalCap SignalRoot SignalHistory SignalTree
open CommonMean CommonSlope CommonBinary
open scoped Classical

variable {A B C Ω : Type} [Fintype A]

def admissible (q δ α τ cost : ℝ) :=
  ∀ {I : Type} [Fintype I] {w x a : I → ℝ}, Law w →
    (∀ i, x i ∈ Icc (0:ℝ) 1) → (∀ i, a i=0 ∨ (a i=1 ∧ x i=1)) →
    q ≤ E w x → δ ≤ E w a →
    α*entropy w x ≤ localGain w x a + τ*CommonMean.charge w x a + cost

def total (μ : A → ℝ) (b : C → A → Bool) (M : C → B → ℝ) (cs : List C)
    {I : Type} [Fintype I] (f : A → I) (l : I → B) : ℝ :=
  match cs with
  | [] => 0
  | i::rest => CommonMean.charge (push μ f) (forecast μ f (b i)) (fun j => M i (l j)) +
      total μ b M rest (refineBy f (b i)) (fun j => l j.1)

def bits {I : Type} [Fintype I] (w : I → ℝ) := Information.entropy w/log 2

lemma prefix_choice {y : ℝ} (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (q δ : ℝ) :
    admissible q δ (2*q-(2*y-1)+price y*rate y) (price y) 0 := by
  intro I _ w x a hw hx ha cap _
  rw [add_zero]
  exact obstruction hy hw hx ha cap

lemma square_choice (q δ z : ℝ) : admissible q δ (2*δ+2*z) 0 (z^2) := by
  intro I _ w x a hw hx _ _ ha
  have e : 0 ≤ entropy w x := SignalMean.nonneg hw fun i => nn (hx i)
  linarith only [gain_basic (a:=a) hw hx,mul_le_mul_of_nonneg_right ha e,
    sq_nonneg (entropy w x-z)]

variable {μ : A → ℝ} {J : A → A → Ω} {label : A → B}
    {b : C → A → Bool} {c : C → Ω → Bool} {M : C → B → ℝ} {q δ α τ cost : ℝ}

lemma total_nonneg (P : Law μ) (b : C → A → Bool) (M : C → B → ℝ)
    (cs : List C) {I : Type} [Fintype I] (f : A → I) (l : I → B) :
    0 ≤ total μ b M cs f l := by
  induction cs generalizing I with
  | nil => simp [total]
  | cons i cs ih =>
    rw [total]
    exact add_nonneg (loss_range (law P f) _ _).1 (ih _ _)

lemma chain {I : Type} [Fintype I] (P : Law μ) (f : A → I) (e : A → Bool) :
    bits (push μ (refineBy f e)) = bits (push μ f) + entropy (push μ f) (forecast μ f e) := by
  unfold bits entropy
  rw [← refine_eq P,SignalSplit.chain,add_div]
  congr 1
  simp only [h,bitH,E,Finset.sum_div,mul_div_assoc]

private lemma assemble {α τ cost n H H₀ H₁ e U u v V R Y : ℝ}
    (ih : α*(H-H₁) ≤ v/log 2+τ*U+n*cost)
    (step : α*e ≤ Y+τ*u+cost) (gain : Y*log 2+v ≤ V)
    (more : H₁=H₀+e) (price : R=u+U) :
    α*(H-H₀) ≤ V/log 2+τ*R+(n+1)*cost := by
  have g : Y+v/log 2 ≤ V/log 2 := by
    rw [le_div_iff₀ ln,add_mul,div_mul_cancel₀ _ ln.ne']
    exact gain
  linarith only [ih,step,g,congrArg (fun t => α*t) more,congrArg (fun t => τ*t) price]

theorem induction_bound (P : Law μ) (g : Tests μ J label b c M q δ)
    (choice : admissible q δ α τ cost) (cs : List C)
    {I S : Type} [Fintype I] [Fintype S] {f : A → I}
    {F : I → I → Finset Ω} {u : S → I → ℝ} {v : S → ℝ}
    (a : Data (push μ f) v u) (hold : Contains μ f J F)
    (l : I → B) (lab : ∀ r, l (f r) = label r)
    (pres : ∀ s (y : B → ℝ), E (u s) (fun i => y (l i)) = E μ (fun r => y (label r)))
    (inj : ∀ r s, f r = f s → (∀ i ∈ cs, b i r = b i s) → r = s) :
    α*(bits μ-bits (push μ f)) ≤ value v u F/log 2+
      τ*total μ b M cs f l+cs.length*cost := by
  induction cs generalizing I S with
  | nil =>
    have eq : Function.Injective f := fun r s eq => inj r s eq (by simp)
    simp only [bits,entropy_injective μ eq,sub_self,mul_zero,total,List.length_nil,
      Nat.cast_zero,zero_mul,add_zero]
    exact div_nonneg (SignalMean.nonneg a.sign fun s =>
      pair_nonneg (a.arms s) (fun _ _ => size_nonneg _)) ln.le
  | cons i cs ih =>
    let m (j : I) := M i (l j)
    have mark (j : I) : m j=0 ∨ m j=1 ∧ forecast μ f (b i) j=1 := by
      rcases g.binary i (l j) with z|z
      · exact Or.inl z
      refine Or.inr ⟨z,flagged P ?_⟩
      intro r eq pr
      apply g.sure i r pr
      rw [←lab r,eq]
      exact z
    have fixed : E (push μ f) m = E μ (fun r => M i (label r)) := by
      unfold m
      rw [formula]
      simp only [lab]
    have cond (s : S) : E (u s) m = E (push μ f) m :=
      (pres s (M i)).trans fixed.symm
    have freq := (g.mean i).trans_eq (SignalSplit.mean P f (b i)).symm
    have loc := choice (law P f) (interval P f (b i)) mark freq ((g.mass i).trans_eq fixed.symm)
    obtain ⟨T,p,z,r⟩ := CommonThreshold.exists_rule (interval P f (b i))
    have D := CommonThreshold.update a r
    rw [refine_eq P] at D
    have prev := ih D (SignalCap.step hold (g.union i)) (fun j => l j.1)
      lab (fun s y => (keep _ _ (fun j => y (l j))).trans (pres s.1 y))
      (by
        intro a t eq tags
        apply inj a t (congrArg Prod.fst eq)
        intro j hj
        rcases List.mem_cons.mp hj with eq'|rest
        · subst j; exact congrArg Prod.snd eq
        · exact tags j rest)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact assemble prev loc (CommonThreshold.gain P a hold (g.union i) r mark cond)
      (chain P f (b i)) (by rw [total])

theorem bound [Fintype B] (P : Law μ) (g : Tests μ J label b c M q δ)
    (choice : admissible q δ α τ cost) (cs : List C) {F : B → B → Finset Ω}
    (hold : Contains μ label J F)
    (inj : ∀ r s, label r = label s → (∀ i ∈ cs, b i r = b i s) → r = s) :
    α*(bits μ-bits (push μ label)) ≤ pair (push μ label) (cap F)/log 2+
      τ*total μ b M cs label id+cs.length*cost := by
  let v : Unit → ℝ := fun _ => 1
  let u : Unit → B → ℝ := fun _ => push μ label
  have a : Data (push μ label) v u := by
    refine ⟨⟨fun _ => zero_le_one,by simp [v]⟩,fun _ => zero_lt_one,fun _ => law P label,?_⟩
    intro i; simp [E,u,v]
  have t1 := induction_bound P g choice cs a hold id (fun _ => rfl)
    (fun _ y => formula μ label y) inj
  unfold value u at t1
  rwa [SignalMean.const a.sign] at t1

end Frankl.CommonTree
