module
public import Frankl.CommonCoarse

/-!
# The total entropy loss under an independent union

The measured population can include points of mass zero. It suffices
to read coordinates that separate the support and its pairwise joins.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonLoss
open Real Finset SignalMean SignalSplit CommonBudget CommonCoarse
open Information (entropy)
open scoped Classical

variable {A C I : Type} [Fintype A] [Fintype I] {μ : A → ℝ}

lemma injective_support (P : Law μ) (f : A → I)
    (inj : ∀ a b, 0 < μ a → 0 < μ b → f a=f b → a=b) :
    entropy (push μ f) = entropy μ := by
  unfold entropy
  rw [← E,formula]
  congr 1
  apply sum_congr rfl
  intro a _
  rcases (P.pos a).eq_or_lt with z|z
  · simp [← z]
  have eq : push μ f (f a) = μ a := by
    unfold push
    rw [sum_eq_single a]
    · simp
    · intro b _ ne
      rcases (P.pos b).eq_or_lt with p|p
      · simp [← p]
      simp [show f b ≠ f a from fun e => ne (inj b a p z e)]
    · simp
  simp [eq]

lemma trivial (P : Law μ) : entropy (push μ (fun _ => ())) = 0 := by
  simp [entropy,push,P.total]

lemma expand (P : Law μ) (f : A → I) (b : A → Bool) :
    entropy (push μ (refineBy f b)) =
    entropy (push μ f)+E (push μ f) (bitH (forecast μ f b)) := by
  rw [← refine_eq P]
  exact chain _ _

variable {U : A → A → A} {q : ℝ} {b : C → A → Bool}

theorem induction_loss (P : Law μ) (hq : 1/2 ≤ q)
    (hom : ∀ i a r, b i (U a r) = (b i a && b i r))
    (m : ∀ i, q ≤ E μ (fun a => miss (b i a))) (cs : List C)
    {T : A → Prop} (inT : ∀ a, 0 < μ a → T a) (outT : ∀ a, 0 < merged μ U a → T a)
    {f : A → I} {V : I → I → I}
    (join : ∀ a r, f (U a r) = V (f a) (f r))
    (inj : ∀ a r, T a → T r → f a=f r → (∀ i ∈ cs, b i a=b i r) → a=r) :
    (entropy μ-entropy (push μ f)) - (entropy (merged μ U)-entropy (push (merged μ U) f))
      ≤ cs.length*CommonParabola.cap q := by
  have W := merge_law P U
  induction cs generalizing I with
  | nil =>
    have i (a r : A) (h₁ : T a) (h₂ : T r) (e : f a=f r) := inj a r h₁ h₂ e (by simp)
    rw [injective_support P f (fun a r p s => i a r (inT a p) (inT r s)),
      injective_support W f (fun a r p s => i a r (outT a p) (outT r s))]
    simp
  | cons i cs ih =>
    let v (a r : I × Bool) := (V a.1 r.1,a.2 && r.2)
    have next : ∀ a r, refineBy f (b i) (U a r) =
        v (refineBy f (b i) a) (refineBy f (b i) r) := by
      intro a r
      simp [refineBy,v,join,hom]
    have t := ih next (by
      intro a r h₁ h₂ eq tags
      apply inj a r h₁ h₂ (congrArg Prod.fst eq)
      intro j hj
      rcases List.mem_cons.mp hj with eq'|rest
      · subst j; exact congrArg Prod.snd eq
      · exact tags j rest)
    rw [expand P,expand W] at t
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [t,loss P U f V join (b i) (hom i) hq (m i)]

theorem bound (P : Law μ) (hq : 1/2 ≤ q)
    (hom : ∀ i a r, b i (U a r) = (b i a && b i r))
    (m : ∀ i, q ≤ E μ (fun a => miss (b i a))) (cs : List C)
    {T : A → Prop} (inT : ∀ a, 0 < μ a → T a) (outT : ∀ a, 0 < merged μ U a → T a)
    (inj : ∀ a r, T a → T r → (∀ i ∈ cs, b i a=b i r) → a=r) :
    entropy μ-entropy (merged μ U) ≤ cs.length*CommonParabola.cap q := by
  have t := induction_loss P hq hom m cs inT outT
    (f:=fun _ => ()) (V:=fun _ _ => ()) (fun _ _ => rfl) (fun a r p s _ => inj a r p s)
  rwa [trivial P,trivial (merge_law P U),sub_zero,sub_zero] at t

end Frankl.CommonLoss
