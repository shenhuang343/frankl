module
public import Frankl.CommonFamily

/-!
# Fit a mixture by using the model posterior as a signal

The reference law is arbitrary on a finite row by label space.
Marginalizing the posterior keeps the true row law. The divergence
of the joint laws equals that of their row marginals.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonMixture
open Real Finset SignalSplit SignalMean SignalFamily CommonKL CommonFamily
open CommonTree CommonBudget CommonSlope CommonBinary
open scoped Classical

variable {R B : Type} [Fintype R] [Fintype B]

def marginal (ν : R × B → ℝ) (r : R) := ∑ b, ν (r,b)
def posterior (p : R → ℝ) (ν : R × B → ℝ) (z : R × B) :=
  p z.1 / marginal ν z.1 * ν z

variable {p : R → ℝ} {ν : R × B → ℝ}

lemma marg_law (Q : Law ν) : Law (marginal ν) := by
  refine ⟨fun _ => sum_nonneg (fun _ _ => Q.pos _),?_⟩
  simpa only [Fintype.sum_prod_type,marginal] using Q.total

lemma absolute (P : Law p) (Q : Law ν) : supports (posterior p ν) ν := by
  intro z h
  exact pos_of_mul_pos_right h (div_nonneg (P.pos _) ((marg_law Q).pos _))

lemma weights (P : Law p) (Q : Law ν) (z : R × B) : 0 ≤ posterior p ν z :=
  mul_nonneg (div_nonneg (P.pos _) ((marg_law Q).pos _)) (Q.pos _)

lemma recover (P : Law p) (s : supports p (marginal ν)) (r : R) :
    ∑ j, posterior p ν (r,j) = p r := by
  simp only [posterior,← mul_sum]
  change p r/marginal ν r * marginal ν r = _
  rcases (P.pos r).eq_or_lt with a|a
  · simp [← a]
  exact div_mul_cancel₀ _ (s r a).ne'

lemma law (P : Law p) (Q : Law ν) (s : supports p (marginal ν)) :
    Law (posterior p ν) := by
  refine ⟨weights P Q,?_⟩
  rw [Fintype.sum_prod_type]
  simp only [recover P s,P.total]

lemma mean (P : Law p) (s : supports p (marginal ν)) (g : R → ℝ) :
    E (posterior p ν) (fun z => g z.1) = E p g := by
  unfold E
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul,recover P s]

lemma KL_preserved (P : Law p) (Q : Law ν) (s : supports p (marginal ν)) :
    D (posterior p ν) ν = D p (marginal ν) := by
  have h (z : R × B) :
      Information.term (posterior p ν z) (ν z) =
        posterior p ν z * (log (p z.1)-log (marginal ν z.1)) := by
    rcases (weights P Q z).eq_or_lt with a|a
    · simp [← a,Information.term]
    have v := absolute P Q z a
    have k : 0 < p z.1 := by
      rcases (P.pos z.1).eq_or_lt with u|u
      · simp [posterior,← u] at a
      exact u
    have t := s z.1 k
    unfold Information.term posterior
    rw [log_mul (div_pos k t).ne' v.ne',log_div k.ne' t.ne',add_sub_cancel_right]
  unfold D
  simp only [h]
  exact congrArg (fun u => u/log 2) (mean P s (fun r => log (p r)-log (marginal ν r)))

lemma more_entropy (P : Law p) (Q : Law ν) (s : supports p (marginal ν)) :
    bits p ≤ bits (posterior p ν) := by
  have cmp (z : R × B) :
      posterior p ν z * log (posterior p ν z) ≤ posterior p ν z*log (p z.1) := by
    rcases (weights P Q z).eq_or_lt with a|a
    · simp [← a]
    apply mul_le_mul_of_nonneg_left _ a.le
    apply log_le_log a
    rw [← recover P s z.1]
    exact single_le_sum (f:=fun j => posterior p ν (z.1,j)) (fun _ _ => weights P Q _)
      (mem_univ z.2)
  have u := sum_le_sum (s:=univ) fun z _ => cmp z
  have b := mean P s (fun r => log (p r))
  unfold E at b
  rw [b] at u
  exact div_le_div_of_nonneg_right (neg_le_neg u) ln.le

lemma entropy_le {v : B → ℝ} (V : Law v) : bits v ≤ log (Fintype.card B)/log 2 := by
  have u := Information.log_sum V.pos (q:=fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ => zero_lt_one)
  simp only [V.total,Information.term,sum_const,card_univ,nsmul_eq_mul,mul_one,
    log_one,sub_zero,one_mul] at u
  apply div_le_div_of_nonneg_right _ ln.le
  unfold Information.entropy
  linarith only [u]

lemma conditional (P : Law p) (Q : Law ν) (s : supports p (marginal ν)) :
    bits p-log (Fintype.card B)/log 2 ≤ given (posterior p ν) Prod.snd := by
  exact sub_le_sub (more_entropy P Q s)
    (entropy_le (SignalSplit.law (law P Q s) Prod.snd))


variable {A I C : Type} [Fintype A] [Fintype I]

omit [Fintype B] in
lemma inherit {μ ν : A → ℝ} {b : C → A → Bool} {M N : C → B → ℝ} (Q : Law ν)
    (s : supports μ ν) (same : ∀ i j, M i j=0 → N i j=0) (cs : List C)
    (f : A → I) (l : I → B) (legal : model ν ν b N cs f l) :
    model μ ν b M cs f l := by
  induction cs generalizing I with
  | nil => exact True.intro
  | cons i cs ih =>
    rw [model] at legal ⊢
    exact ⟨fun j t h => legal.1 j (support_push Q s f j t) (same i (l j) h),
      ih _ _ legal.2⟩

variable [DecidableEq C]

lemma transfer {μ ν : A → ℝ} {X : A → Finset C} {label : A → B}
    (P : Law μ) (Q : Law ν) (s : supports μ ν) (cs : List C)
    (legal : fits ν ν X label cs) : fits μ ν X label cs := by
  refine inherit Q s ?_ cs label id legal
  intro i j z
  have eq : incidence μ X label i j ≠ 0 := by
    intro e; simp [mark,e] at z
  have g : 0 < incidence μ X label i j := lt_of_le_of_ne
    (Finset.sum_nonneg (fun a _ => by
      split
      · exact mul_nonneg (P.pos _) (by unfold present; split <;> norm_num)
      · exact le_rfl)) (Ne.symm eq)
  obtain ⟨a,e,t⟩ := witness g
  have h := pos_of_mul_pos_right t (P.pos a)
  have l := pos_of_mul_pos_left t h.le
  have u : 0 < incidence ν X label i j := by
    apply sum_pos'
    · intro a _
      split
      · exact mul_nonneg (Q.pos _) (by unfold present; split <;> norm_num)
      · exact le_rfl
    · exact ⟨a,mem_univ _,by rw [ite_eq_left e]; exact mul_pos (s a l) h⟩
  exact ite_eq_right u.ne'

def regular (ν : R × B → ℝ) (X : R → Finset C) (cs : List C) :=
  fits ν ν (fun z => X z.1) Prod.snd cs

variable {X : R → Finset C} {F : Finset (Finset C)} {y : ℝ}

theorem approximation (P : Law p) (Q : Law ν) (s : supports p (marginal ν))
    (closed : SignalFamily.Closed F) (hF : 0 < F.card)
    (rows : ∀ a, 0 < p a → X a ∈ F) (hy : y ∈ Set.Ioc (1/2:ℝ) (5/8))
    (bound : ∀ i, freq p X i ≤ 1-y)
    (cs : List C) (inj : ∀ a r, (∀ i ∈ cs, bit X i a=bit X i r) → a=r)
    (test : regular ν X cs) :
    rate y*capacity F ≤ capacity F-bits p+log (Fintype.card B)/log 2+D p (marginal ν) := by
  let x (z : R × B) := X z.1
  have m := law P Q s
  have a := absolute P Q
  have g (z : R × B) (u : 0 < posterior p ν z) : x z ∈ F := by
    apply rows
    rcases (P.pos z.1).eq_or_lt with h|h
    · simp [posterior,← h] at u
    exact h
  have h (i : C) : freq (posterior p ν) x i ≤ 1-y :=
    (mean P s (present X i)).trans_le (bound i)
  have j : ∀ r t : R × B, r.2=t.2 → (∀ i ∈ cs, bit x i r=bit x i t) → r=t :=
    fun r t e c => Prod.ext (inj r.1 t.1 c) e
  have v := kl m Q a closed hF g hy h cs j (transfer m Q a cs test)
  rw [KL_preserved P Q s] at v
  have non := CommonKL.nonneg (SignalSplit.law m Prod.snd) (SignalSplit.law Q Prod.snd)
    (support_push Q a Prod.snd)
  linarith only [v,non,conditional P Q s]

theorem exact_mixture (Q : Law ν) (closed : SignalFamily.Closed F)
    (rows : ∀ a, 0 < marginal ν a → X a ∈ F) (pos : 0 ≤ y)
    (bound : ∀ i, freq (marginal ν) X i ≤ 1-y)
    (cs : List C) (inj : ∀ a r, (∀ i ∈ cs, bit X i a=bit X i r) → a=r)
    (test : regular ν X cs) :
    2*y*(bits (marginal ν)-log (Fintype.card B)/log 2) ≤ capacity F := by
  have p := marg_law Q
  have e : posterior (marginal ν) ν = ν := by
    funext z
    have l : ν z ≤ marginal ν z.1 :=
      single_le_sum (f:=fun j => ν (z.1,j)) (fun _ _ => Q.pos _) (mem_univ z.2)
    rcases (p.pos z.1).eq_or_lt with h|h
    · have t := le_antisymm (l.trans h.ge) (Q.pos z)
      simp [posterior,t]
    unfold posterior
    rw [div_self h.ne',one_mul]
  have c := conditional p Q (fun _ h => h)
  rw [e] at c
  let x (z : R × B) := X z.1
  have g (z : R × B) (u : 0 < ν z) : x z ∈ F :=
    rows _ (u.trans_le (single_le_sum (f:=fun j => ν (z.1,j)) (fun _ _ => Q.pos _)
      (mem_univ z.2)))
  have h (i : C) : freq ν x i ≤ 1-y := by
    have b := mean p (ν:=ν) (fun _ h => h) (present X i)
    rw [e] at b
    exact b.trans_le (bound i)
  have j : ∀ r t : R × B, r.2=t.2 → (∀ i ∈ cs, bit x i r=bit x i t) → r=t :=
    fun r t e c => Prod.ext (inj r.1 t.1 c) e
  exact (mul_le_mul_of_nonneg_left c (by positivity)).trans
    (exact_case Q closed g pos h cs j test)

end Frankl.CommonMixture
