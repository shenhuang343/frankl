module
public import Frankl.SignalMean

/-!
# Refining a finite partition by one binary question

True means absent. The probability forecast is set to one on a null cell.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalSplit
open Real Finset SignalMean
open scoped Classical

variable {A I : Type*} [Fintype A] [Fintype I]

def push (μ : A → ℝ) (f : A → I) (i : I) := ∑ a, if f a = i then μ a else 0

def child (w x : I → ℝ) (i : I × Bool) := w i.1 * if i.2 then x i.1 else 1-x i.1
def refineBy (f : A → I) (b : A → Bool) (a : A) : I × Bool := (f a,b a)
def forecast (μ : A → ℝ) (f : A → I) (b : A → Bool) (i : I) :=
  if push μ f i = 0 then 1 else push μ (refineBy f b) (i,true) / push μ f i
def miss (b : Bool) : ℝ := if b then 1 else 0

variable {μ : A → ℝ} {w x : I → ℝ} {f : A → I} {b : A → Bool}

lemma formula (μ : A → ℝ) (f : A → I) (g : I → ℝ) :
    E (push μ f) g = E μ (fun a => g (f a)) := by
  unfold E push
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma law (p : Law μ) (f : A → I) : Law (push μ f) := by
  refine ⟨fun i => sum_nonneg fun a _ => ?_, ?_⟩
  · split <;> simp [p.pos a]
  · simpa [E,p.total] using formula μ f (fun _ => 1)

omit [Fintype I] in
lemma witness {i : I} (h : 0 < push μ f i) : ∃ a, f a = i ∧ 0 < μ a := by
  by_contra! bad
  apply h.not_ge
  exact sum_nonpos fun a _ => by split <;> simp_all

lemma entropy_injective (μ : A → ℝ) (inj : Function.Injective f) :
    Information.entropy (push μ f) = Information.entropy μ := by
  have h (a : A) : push μ f (f a) = μ a := by
    simp [push,inj.eq_iff]
  unfold Information.entropy
  rw [← E,formula]
  simp only [h,E]

omit [Fintype I] in
lemma split_mass (μ : A → ℝ) (f : A → I) (b : A → Bool) (i : I) :
    push μ (refineBy f b) (i,true) + push μ (refineBy f b) (i,false) = push μ f i := by
  unfold push
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  cases h : b a <;> simp [refineBy,h]

lemma interval (p : Law μ) (f : A → I) (b : A → Bool) (i : I) :
    forecast μ f b i ∈ Set.Icc (0:ℝ) 1 := by
  unfold forecast
  split
  · exact ⟨zero_le_one,le_rfl⟩
  next h =>
    have H := law p (refineBy f b)
    have u := lt_of_le_of_ne (law p f |>.pos i) (Ne.symm h)
    exact ⟨div_nonneg (H.pos _) u.le, (div_le_iff₀ u).mpr
      (by linarith only [split_mass μ f b i,H.pos (i,false)])⟩

lemma refine_eq (p : Law μ) (f : A → I) (b : A → Bool) :
    child (push μ f) (forecast μ f b) = push μ (refineBy f b) := by
  have t (i : I) : push μ f i*forecast μ f b i = push μ (refineBy f b) (i,true) := by
    unfold forecast
    split
    next h =>
      have u := law p (refineBy f b)
      rw [h,zero_mul]
      linarith only [u.pos (i,true),u.pos (i,false),split_mass μ f b i,h]
    next h => exact mul_div_cancel₀ _ h
  funext ⟨i,r⟩
  cases r
  · simp only [child,Bool.false_eq_true,ite_false]
    linarith only [t i,split_mass μ f b i]
  · exact t i

lemma flagged {i : I} (p : Law μ) (h : ∀ a, f a = i → 0 < μ a → b a=true) :
    forecast μ f b i = 1 := by
  have u : push μ (refineBy f b) (i,false) = 0 := by
    refine le_antisymm (le_of_not_gt fun z => ?_) ((law p _).pos _)
    obtain ⟨a,ha,pa⟩ := witness z
    have y := congrArg Prod.snd ha
    have t := h a (congrArg Prod.fst ha) pa
    change b a = false at y
    simp [y] at t
  have k := split_mass μ f b i
  rw [u,add_zero] at k
  unfold forecast
  split
  · rfl
  next z => rw [k,div_self z]

lemma child_mean (w x : I → ℝ) (g : I × Bool → ℝ) :
    E (child w x) g = E w (fun i => x i*g (i,true)+(1-x i)*g (i,false)) := by
  unfold E
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,child,Bool.false_eq_true,ite_false,ite_true,mul_assoc,mul_add]

lemma keep (w x g : I → ℝ) : E (child w x) (fun i => g i.1) = E w g := by
  rw [child_mean]
  congr 1
  funext i
  ring

lemma child_law (p : Law w) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) : Law (child w x) := by
  constructor
  · rintro ⟨i,t⟩
    apply mul_nonneg (p.pos i)
    cases t
    · exact sub_nonneg.mpr (hx i).2
    · exact (hx i).1
  · simpa [E,p.total] using keep w x (fun _ => 1)

lemma mean (p : Law μ) (f : A → I) (b : A → Bool) :
    E (push μ f) (forecast μ f b) = E μ (fun a => miss (b a)) := by
  have h := formula μ (refineBy f b) (fun i => miss i.2)
  rw [← refine_eq p f b,child_mean] at h
  simp [miss,refineBy] at h
  exact h

lemma log_expand (x y : ℝ) : x*y*log (x*y) = x*y*log x+x*y*log y := by
  by_cases h : x=0
  · simp [h]
  by_cases k : y=0
  · simp [k]
  rw [log_mul h k]
  ring

lemma chain (w x : I → ℝ) :
    Information.entropy (child w x) = Information.entropy w + E w (bitH x) := by
  unfold Information.entropy E
  rw [Fintype.sum_prod_type,← sum_neg_distrib]
  simp only [Fintype.sum_bool,child,Bool.false_eq_true,ite_false,ite_true]
  rw [← sum_neg_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [log_expand,log_expand]
  simp only [bitH,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  ring

end Frankl.SignalSplit
