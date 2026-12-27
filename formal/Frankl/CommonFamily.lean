module
public import Frankl.CommonBudget

/-!
# The obstruction for arbitrary numbers of coordinates

A column is marked if it has zero incidence conditional on the
label. The model need only pass the prefix test at unmarked cells
reachable under the true law. Extra rows of the model are allowed.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonFamily
open Real Set SignalMean SignalSplit SignalCap SignalFamily SignalTree
open CommonBudget CommonSlope CommonBinary CommonTree
open scoped Classical

variable {A B C Ω : Type} [Fintype A] [Fintype B]

def rateCost (μ : A → ℝ) (b : C → A → Bool) (M : C → B → ℝ)
    (cs : List C) (label : A → B) := total μ b M cs label id

def given (μ : A → ℝ) (label : A → B) := bits μ-bits (push μ label)

variable {μ ν : A → ℝ} {J : A → A → Ω} {label : A → B}
    {b : C → A → Bool} {c : C → Ω → Bool} {M : C → B → ℝ} {q δ y : ℝ}

theorem test (P : Law μ) (g : Tests μ J label b c M q δ) (hy : y ∈ Ioc (1/2:ℝ) (5/8))
    (cs : List C) {F : Finset Ω} (hold : ∀ a r, 0 < μ a → 0 < μ r → J a r ∈ F)
    (inj : ∀ a r, label a=label r → (∀ i ∈ cs, b i a=b i r) → a=r) :
    (2*q-(2*y-1)+price y*rate y)*given μ label ≤
      capacity F+price y*rateCost μ b M cs label := by
  have t := CommonTree.bound P g (prefix_choice hy q δ) cs
    (F := fun _ _ => F) hold inj
  have u : pair (push μ label) (cap (fun _ _ => F)) = size F := by
    unfold pair cap
    simp only [SignalMean.const (law P label)]
  rw [u,mul_zero,add_zero] at t
  exact t

lemma eliminate {L H R : ℝ} (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (eh : H ≤ L)
    (t : (2*y-(2*y-1)+price y*rate y)*H ≤ L+price y*R) :
    rate y*L ≤ L-H+R := by
  obtain ⟨u,v⟩ := price_bounds hy
  apply le_of_mul_le_mul_left _ (show 0 < price y by linarith only [u])
  linarith only [t,mul_nonneg (sub_nonneg.mpr eh) (sub_nonneg.mpr v.le)]

variable [DecidableEq C] {F : Finset (Finset C)} {X : A → Finset C}

def forecastCost (μ : A → ℝ) (X : A → Finset C) (label : A → B) (cs : List C) :=
  rateCost μ (bit X) (mark μ X label) cs label

def fits (μ ν : A → ℝ) (X : A → Finset C) (label : A → B) (cs : List C) :=
  CommonKL.model μ ν (bit X) (mark μ X label) cs label id

omit [Fintype B] in
lemma tests (P : Law μ) (mean : ∀ i, freq μ X i ≤ 1-q) :
    Tests μ (fun a r => X a ∪ X r) label (bit X) (bit id) (mark μ X label) q 0 := by
  refine ⟨?_,?_,?_,?_,fun i a => SignalFamily.sure P i a⟩
  · intro i a r; simp [bit,Finset.mem_union]
  · intro i
    apply le_trans _ (omission P i (mean i))
    linarith
  · intro i
    apply SignalMean.nonneg P
    intro a
    unfold mark
    split <;> norm_num
  · intro i r
    unfold mark
    split <;> simp

theorem family (P : Law μ) (closed : SignalFamily.Closed F) (rows : ∀ a, 0 < μ a → X a ∈ F)
    (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (mean : ∀ i, freq μ X i ≤ 1-q)
    (cs : List C) (inj : ∀ a r, label a=label r → (∀ i ∈ cs, bit X i a=bit X i r) → a=r) :
    (2*q-(2*y-1)+price y*rate y)*given μ label ≤
      capacity F+price y*forecastCost μ X label cs :=
  test P (tests P mean) hy cs (fun a r ha hr => closed _ (rows a ha) _ (rows r hr)) inj

theorem gap (P : Law μ) (closed : SignalFamily.Closed F) (hF : 0 < F.card)
    (rows : ∀ a, 0 < μ a → X a ∈ F)
    (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (mean : ∀ i, freq μ X i ≤ 1-y)
    (cs : List C) (inj : ∀ a r, label a=label r → (∀ i ∈ cs, bit X i a=bit X i r) → a=r) :
    rate y*capacity F ≤ capacity F-given μ label+forecastCost μ X label cs := by
  have H : given μ label ≤ capacity F := by
    apply CommonBudget.input_bound P hF rows
    intro a r e eq
    apply inj a r e
    intro i _
    simp only [bit,eq]
  exact eliminate hy H (family P closed rows hy mean cs inj)

theorem kl (P : Law μ) (Q : Law ν) (s : CommonKL.supports μ ν)
    (closed : SignalFamily.Closed F) (hF : 0 < F.card) (rows : ∀ a, 0 < μ a → X a ∈ F)
    (hy : y ∈ Ioc (1/2:ℝ) (5/8)) (mean : ∀ i, freq μ X i ≤ 1-y)
    (cs : List C) (inj : ∀ a r, label a=label r → (∀ i ∈ cs, bit X i a=bit X i r) → a=r)
    (model : fits μ ν X label cs) :
    rate y*capacity F + CommonKL.D (push μ label) (push ν label) ≤
      capacity F-given μ label+CommonKL.D μ ν := by
  have t := gap P closed hF rows hy mean cs inj
  have g := CommonKL.sum_le P Q s (bit X) (mark μ X label)
    (tests (label:=label) P mean).binary cs label id model inj
  unfold forecastCost rateCost at t
  linarith only [g,t]


lemma endpoint {H L : ℝ} (positive : 0 ≤ q) (zero : 0 ≤ L)
    (u : ∀ y ∈ Ioc (1/2:ℝ) (5/8), (2*q-(2*y-1)+price y*rate y)*H ≤ L) :
    2*q*H ≤ L := by
  by_contra! bad
  have a : 0 < H := pos_of_mul_pos_right (zero.trans_lt bad) (by positivity)
  let b := min (1/8) ((2*q*H-L)/(4*H))
  have g := sub_pos.mpr bad
  have t : 0 < b := lt_min (by norm_num) (by positivity)
  have j : 1/2+b ∈ Ioc (1/2:ℝ) (5/8) :=
    ⟨by linarith,by linarith only [show b ≤ 1/8 from min_le_left _ _]⟩
  have v := (le_div_iff₀ (show 0 < 4*H by positivity)).mp
    (show b ≤ (2*q*H-L)/(4*H) from min_le_right _ _)
  have k : 0 ≤ rate (1/2+b) :=
    div_nonneg (sub_nonneg.mpr (unit _)) (hpos j).le
  have w : 0 ≤ price (1/2+b) := by linarith only [(price_bounds j).1]
  linarith only [mul_nonneg (mul_nonneg w k) a.le,v,u _ j,bad]

theorem exact_case (P : Law μ) (closed : SignalFamily.Closed F) (rows : ∀ a, 0 < μ a → X a ∈ F)
    (positive : 0 ≤ q) (mean : ∀ i, freq μ X i ≤ 1-q) (cs : List C)
    (inj : ∀ a r, label a=label r → (∀ i ∈ cs, bit X i a=bit X i r) → a=r)
    (model : fits μ μ X label cs) :
    2*q*given μ label ≤ capacity F := by
  have g : forecastCost μ X label cs ≤ 0 := by
    have j := CommonKL.sum_le P P (fun _ h => h) (bit X) (mark μ X label)
      (tests (label:=label) P mean).binary cs label id model inj
    simpa [forecastCost,rateCost,CommonKL.D,Information.term] using j
  apply endpoint (L:=capacity F) positive (div_nonneg (size_nonneg F) ln.le)
  intro y hy
  have u := family P closed rows hy mean cs inj
  linarith only [u,mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ price y by linarith only [(price_bounds hy).1]) g]

end Frankl.CommonFamily
