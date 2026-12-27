module
public import Frankl.CommonTree

/-!
# Comparing the forecast cost with a model

At all reachable unmarked prefixes the model predicts omission
with probability at most one half. Only the true law has to obey the
marks. Future coordinates and the choice of the label may be dependent.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonKL
open Real Set Information SignalSplit SignalMean CommonTree CommonBinary CommonSlope
open scoped Classical

variable {A B I C : Type} [Fintype A] [Fintype I]

def supports {D : Type} (μ ν : D → ℝ) := ∀ a, 0 < μ a → 0 < ν a

def D (μ ν : A → ℝ) := (∑ i, term (μ i) (ν i))/log 2

def model (μ ν : A → ℝ) (b : C → A → Bool) (M : C → B → ℝ) (cs : List C)
    {I : Type} [Fintype I] (f : A → I) (l : I → B) : Prop :=
  match cs with
  | [] => True
  | i::rest => (∀ j, 0 < push μ f j → M i (l j)=0 → forecast ν f (b i) j ≤ 1/2) ∧
      model μ ν b M rest (refineBy f (b i)) (fun j => l j.1)

omit [Fintype I] in
lemma positive {μ : A → ℝ} (P : Law μ) (f : A → I) (a : A) (ha : 0 < μ a) :
    0 < push μ f (f a) := by
  exact Finset.sum_pos' (fun j _ => by split <;> simp [P.pos j])
    ⟨a,Finset.mem_univ a,by simpa using ha⟩

variable {μ ν : A → ℝ} {f : A → I} {x y : ℝ}

omit [Fintype I] in
lemma support_push (Q : Law ν) (s : supports μ ν) (f : A → I) :
    supports (push μ f) (push ν f) := by
  intro i hi
  obtain ⟨a,rfl,p⟩ := witness hi
  exact positive Q f a (s a p)

lemma nonneg (p : Law μ) (q : Law ν) (s : supports μ ν) : 0 ≤ D μ ν := by
  have h := log_sum p.pos q.pos s
  rw [p.total,q.total] at h
  exact div_nonneg (by simpa [term] using h) ln.le

lemma injective (μ ν : A → ℝ) (inj : Function.Injective f) :
    D (push μ f) (push ν f) = D μ ν := by
  have a (w : A → ℝ) (i : A) : push w f (f i) = w i := by simp [push,inj.eq_iff]
  have t := formula μ f (fun j => log (push μ f j)-log (push ν f j))
  simp only [a] at t
  exact congrArg (fun u => u/log 2) t

lemma binary (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (s : 0 < x → 0 < y) (s' : x < 1 → y < 1)
    (m : ℝ) (legal : m=0 → y ≤ 1/2) (hm : m=0 ∨ m=1) :
    loss x m * log 2 ≤ term x y + term (1-x) (1-y) := by
  have n : 0 ≤ term x y+term (1-x) (1-y) := by
    linarith only [term_ge_sub hx.1 hy.1 s,term_ge_sub (sub_nonneg.mpr hx.2)
      (sub_nonneg.mpr hy.2) (fun u => sub_pos.mpr (s' (sub_pos.mp u)))]
  rcases hm with rfl|rfl
  · rw [loss,ite_eq_right zero_ne_one]
    rcases le_or_gt x (1/2) with l|l
    · rw [max_eq_left l,half,sub_self,zero_mul]; exact n
    rw [max_eq_right l.le,h,sub_mul,div_mul_cancel₀ _ ln.ne']
    have i := legal rfl
    have j := s (show 0 < x by linarith)
    have k : 0 < 1-y := by linarith
    have u := log_le_sub_one_of_pos (mul_pos (show (0:ℝ)<2 by norm_num) j)
    have v := log_le_sub_one_of_pos (mul_pos (show (0:ℝ)<2 by norm_num) k)
    rw [log_mul (by norm_num) j.ne'] at u
    rw [log_mul (by norm_num) k.ne'] at v
    simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,term]
    linarith only [mul_le_mul_of_nonneg_left u hx.1,
      mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hx.2),
      mul_nonneg (show 0 ≤ 2*x-1 by linarith) (show 0 ≤ 1-2*y by linarith)]
  · simpa [loss] using n

private lemma scale {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (supp : 0 < x → 0 < y) :
    term (a*x) (b*y) = x*term a b+a*term x y := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,term]
  unfold term
  rw [log_mul ha.ne' h.ne',log_mul hb.ne' (supp h).ne']
  ring

lemma cell (P : Law μ) (Q : Law ν) (s : supports μ ν) (f : A → I) (b : A → Bool)
    (i : I) (m : ℝ) (legal : 0 < push μ f i → m=0 → forecast ν f b i ≤ 1/2)
    (hm : m=0 ∨ m=1) :
    term (push μ f i) (push ν f i) + push μ f i*loss (forecast μ f b i) m*log 2 ≤
      ∑ r, term (push μ (refineBy f b) (i,r)) (push ν (refineBy f b) (i,r)) := by
  have h := support_push Q s (refineBy f b)
  rw [← refine_eq P,← refine_eq Q] at h ⊢
  rw [Fintype.sum_bool]
  simp only [child,ite_true,Bool.false_eq_true,ite_false]
  rcases (law P f |>.pos i).eq_or_lt with a|a
  · simp [← a,term]
  have d := support_push Q s f i a
  have X := interval P f b i
  have Y := interval Q f b i
  have left (p : 0 < forecast μ f b i) : 0 < forecast ν f b i :=
    pos_of_mul_pos_right (h (i,true) (mul_pos a p)) d.le
  have right' (p : forecast μ f b i < 1) : forecast ν f b i < 1 :=
    sub_pos.mp (pos_of_mul_pos_right (h (i,false) (mul_pos a (sub_pos.mpr p))) d.le)
  rw [scale a d X.1 left,scale a d (sub_nonneg.mpr X.2)
    (fun z => sub_pos.mpr (right' (sub_pos.mp z)))]
  linarith only [mul_le_mul_of_nonneg_left (binary X Y left right' m (legal a) hm) a.le]

lemma step (P : Law μ) (Q : Law ν) (s : supports μ ν)
    (f : A → I) (b : A → Bool) (m : I → ℝ)
    (legal : ∀ i, 0 < push μ f i → m i=0 → forecast ν f b i ≤ 1/2)
    (hm : ∀ i, m i=0 ∨ m i=1) :
    D (push μ f) (push ν f) + CommonMean.charge (push μ f) (forecast μ f b) m ≤
      D (push μ (refineBy f b)) (push ν (refineBy f b)) := by
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    cell P Q s f b i (m i) (legal i) (hm i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Fintype.sum_prod_type
    (fun i => term (push μ (refineBy f b) i) (push ν (refineBy f b) i))] at t
  unfold D CommonMean.charge E
  rw [le_div_iff₀ ln,add_mul,div_mul_cancel₀ _ ln.ne']
  exact t

theorem sum_le (P : Law μ) (Q : Law ν) (s : supports μ ν)
    (b : C → A → Bool) (M : C → B → ℝ) (binary : ∀ i j, M i j=0 ∨ M i j=1)
    (cs : List C) (f : A → I) (l : I → B)
    (legal : model μ ν b M cs f l)
    (inj : ∀ a r, f a=f r → (∀ i ∈ cs, b i a=b i r) → a=r) :
    D (push μ f) (push ν f)+total μ b M cs f l ≤ D μ ν := by
  induction cs generalizing I with
  | nil =>
    have e : Function.Injective f := fun a r eq => inj a r eq (by simp)
    rw [total,add_zero,injective _ _ e]
  | cons i cs ih =>
    rw [model] at legal
    rw [total]
    have a := step P Q s f (b i) (fun j => M i (l j)) legal.1 (fun j => binary i (l j))
    have u := ih (refineBy f (b i)) (fun j => l j.1) legal.2 (by
      intro r t eq test
      apply inj r t (congrArg Prod.fst eq)
      intro j hj
      rcases List.mem_cons.mp hj with e|z
      · subst j; exact congrArg Prod.snd eq
      · exact test j z)
    exact le_trans (by rw [← add_assoc]; exact add_le_add_left a _) u

end Frankl.CommonKL
