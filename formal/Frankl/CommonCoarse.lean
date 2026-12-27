module
public import Frankl.CommonParabola

/-!
# Combining prefix cells

A coarser cell changes the prediction by averaging the omission
probabilities. Log-sum handles the cases of an empty cell, and of
an endpoint forecast in a cell of positive mass.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonCoarse
open Real Finset SignalMean SignalSplit
open Information (term log_sum)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]

lemma contract {u w : I → ℝ} (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (s : ∀ i, 0 < u i → 0 < w i) (f : I → J) :
    ∑ j, term (push u f j) (push w f j) ≤ ∑ i, term (u i) (w i) := by
  have h (j : J) : term (push u f j) (push w f j) ≤
      ∑ i, if f i=j then term (u i) (w i) else 0 := by
    have a (i : I) : 0 ≤ if f i=j then u i else 0 := by split <;> simp [hu i]
    have b (i : I) : 0 ≤ if f i=j then w i else 0 := by split <;> simp [hw i]
    apply le_trans (log_sum a b ?_)
    · apply sum_le_sum
      intro i _
      split <;> simp [term]
    · intro i
      split
      · exact s i
      · simp
  have z := sum_le_sum (s:=univ) (fun j _ => h j)
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i =>
    if f i=j then term (u i) (w i) else 0)] at z
  simpa using z

lemma scaled (w x : ℝ) : term (w*x) w = w*(x*log x) := by
  unfold term
  rcases eq_or_ne w 0 with h|h
  · simp [h]
  rcases eq_or_ne x 0 with b|b
  · simp [b]
  rw [log_mul h b]
  ring

lemma binary_sum (w x : I → ℝ) :
    E w (bitH x) = -((∑ i, term (w i*x i) (w i))+
      ∑ i, term (w i*(1-x i)) (w i)) := by
  rw [← sum_add_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [scaled,scaled]
  unfold bitH
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  ring

lemma conditional {w x : I → ℝ} {y : J → ℝ} {g : I → J} (hw : Law w)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (avg : ∀ j, push (fun i => w i*x i) g j = push w g j*y j) :
    E w (bitH x) ≤ E (push w g) (bitH y) := by
  have split (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) : ∑ j, term
      (push (fun i => w i*u i) g j) (push w g j) ≤ ∑ i, term (w i*u i) (w i) :=
    contract (fun i => mul_nonneg (hw.pos i) (hu i)) hw.pos
      (fun i h => pos_of_mul_pos_left h (hu i)) g
  have p := split x (fun i => (hx i).1)
  have q := split (fun i => 1-x i) (fun i => sub_nonneg.mpr (hx i).2)
  have other (j : J) : push (fun i => w i*(1-x i)) g j = push w g j*(1-y j) := by
    rw [mul_sub,mul_one,← avg]
    unfold push
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    split <;> ring
  simp only [avg] at p
  simp only [other] at q
  rw [binary_sum,binary_sum]
  exact neg_le_neg (add_le_add p q)

def selected (w : I → ℝ) (b : I → Bool) (i : I) := if b i then w i else 0

omit [Fintype J] in
lemma compose (μ : A → ℝ) (f : A → I) (g : I → J) :
    push (push μ f) g = push μ (fun a => g (f a)) := by
  funext j
  have a := formula μ f (fun i => if g i = j then 1 else 0)
  simpa [E,push] using a

omit [Fintype J] in
lemma commute (μ : A → ℝ) (f : A → J) (b : J → Bool) :
    selected (push μ f) b = push (selected μ (fun i => b (f i))) f := by
  funext j
  by_cases k : b j = true
  · simp only [selected,push,k,ite_true]
    apply sum_congr rfl
    intro i _
    by_cases h : f i = j <;> simp [h,k]
  · simp only [selected,push,k]
    symm
    apply sum_eq_zero
    intro i _
    by_cases h : f i = j <;> simp [h,k]

lemma prediction {μ : A → ℝ} (P : Law μ) (f : A → I) (b : A → Bool) :
    push (selected μ b) f = fun i => push μ f i*forecast μ f b i := by
  funext i
  have t := congrFun (refine_eq P f b) (i,true)
  change push μ f i*forecast μ f b i=push μ (refineBy f b) (i,true) at t
  rw [t]
  apply sum_congr rfl
  intro a _
  cases h : b a <;> simp [refineBy,selected,h]

omit [Fintype I] in
lemma pair_push (μ : A → ℝ) (f : A → I) :
    push (CommonBudget.joint μ) (fun z => (f z.1,f z.2)) =
      CommonBudget.joint (push μ f) := by
  funext z
  unfold push CommonBudget.joint
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  obtain ⟨s,t⟩ := z
  by_cases a : f i=s <;> by_cases b : f j=t <;> simp [a,b]

omit [Fintype A] in
lemma selected_pair (μ : A → ℝ) (b : A → Bool) :
    selected (CommonBudget.joint μ) (fun z => b z.1 && b z.2) =
      CommonBudget.joint (selected μ b) := by
  funext z
  cases a : b z.1 <;> cases c : b z.2 <;> simp [selected,CommonBudget.joint,a,c]

lemma pair_merge (μ : A → ℝ) (U : A → A → A) (f : A → I) (V : I → I → I)
    (join : ∀ a b, f (U a b) = V (f a) (f b)) :
    push (CommonBudget.merged μ U) f = CommonBudget.merged (push μ f) V := by
  unfold CommonBudget.merged
  rw [compose,← pair_push,compose]
  simp only [join]

open CommonBudget

lemma pair_selected (μ : A → ℝ) (U : A → A → A) (f : A → I) (V : I → I → I)
    (join : ∀ a b, f (U a b) = V (f a) (f b)) (b : A → Bool)
    (hom : ∀ a r, b (U a r) = (b a && b r)) :
    push (selected (merged μ U) b) f = merged (push (selected μ b) f) V := by
  have key : selected (merged μ U) b = merged (selected μ b) U := by
    unfold merged
    rw [commute]
    simp only [hom,selected_pair]
  rw [key,pair_merge _ U f V join]

lemma joint_law {μ : A → ℝ} (hw : Law μ) : Law (joint μ) := by
  refine ⟨fun z => mul_nonneg (hw.pos _) (hw.pos _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint,← mul_sum,hw.total,mul_one]

theorem union_bit {μ : A → ℝ} (P : Law μ) (U : A → A → A) (f : A → I) (V : I → I → I)
    (join : ∀ a b, f (U a b) = V (f a) (f b)) (b : A → Bool)
    (hom : ∀ a r, b (U a r) = (b a && b r)) :
    pair (push μ f) (iidH (forecast μ f b)) ≤
      E (push (merged μ U) f) (bitH (forecast (merged μ U) f b)) := by
  let w := push μ f
  let x := forecast μ f b
  let g (z : I × I) := V z.1 z.2
  let p (z : I × I) := x z.1*x z.2
  have h (z : I × I) : p z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (interval P f b z.1).1 (interval P f b z.2).1,
     (mul_le_of_le_one_right (interval P f b z.1).1 (interval P f b z.2).2).trans
      (interval P f b z.1).2⟩
  have key : (fun z => joint w z*p z) = joint (push (selected μ b) f) := by
    rw [prediction P]
    funext z
    unfold joint w p x
    ring
  have e : push (joint w) g = push (merged μ U) f := (pair_merge μ U f V join).symm
  have avg (j : I) : push (fun z => joint w z*p z) g j =
      push (joint w) g j * forecast (merged μ U) f b j := by
    rw [key,e]
    change merged (push (selected μ b) f) V j = _
    rw [← pair_selected μ U f V join b hom,prediction (merge_law P U)]
  have t := conditional (joint_law (SignalSplit.law P f)) h avg
  rw [e] at t
  apply le_trans (le_of_eq ?_) t
  unfold E pair
  rw [Fintype.sum_prod_type]
  simp only [joint,E,p,x,bitH,iidH,Finset.mul_sum,mul_assoc]

theorem loss {μ : A → ℝ} (P : Law μ) (U : A → A → A) (f : A → I) (V : I → I → I)
    (join : ∀ a b, f (U a b) = V (f a) (f b)) (b : A → Bool)
    (hom : ∀ a r, b (U a r) = (b a && b r)) {q : ℝ} (hq : 1/2 ≤ q)
    (omitBit : q ≤ E μ (fun a => miss (b a))) :
    E (push μ f) (bitH (forecast μ f b)) -
    E (push (merged μ U) f) (bitH (forecast (merged μ U) f b)) ≤ CommonParabola.cap q := by
  rw [← SignalSplit.mean P f] at omitBit
  exact (sub_le_sub_left (union_bit P U f V join b hom) _).trans
    ((CommonParabola.mean (SignalSplit.law P f) (interval P f b) (hq.trans omitBit)).trans
    (CommonParabola.cap_mono hq omitBit))

end Frankl.CommonCoarse
