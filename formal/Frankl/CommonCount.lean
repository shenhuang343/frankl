module
public import Frankl.CommonLoss

/-!
# An explicit lower bound for the number of remaining coordinates

The choice of representatives need only satisfy the covering
condition. Unused coordinates and duplicate columns are permitted.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonCount
open Real Finset SignalFamily SignalSplit SignalMean CommonBlocks CommonBudget CommonTree
open scoped Classical

variable {C : Type} [Fintype C] [DecidableEq C]
variable {F : Finset (Finset C)} {R : Finset C} {r : C → C} {P : ℝ}

omit [Fintype C] in
lemma included (S : Finset C) (h : 0 < labels F R S) : S ⊆ R := by
  obtain ⟨a,rfl,_⟩ := witness h
  exact inter_subset_right

lemma united (hF : 0 < F.card) (S : Finset C)
    (h : 0 < merged (labels F R) (fun a b => a ∪ b) S) : S ⊆ R := by
  have W : Law (labels F R) := law (uniform_law hF) _
  obtain ⟨z,rfl,ha⟩ := witness h
  exact union_subset (included _ (pos_of_mul_pos_left ha (W.pos _)))
    (included _ (pos_of_mul_pos_right ha (W.pos _)))

lemma omission (hF : 0 < F.card) (bound : ∀ i, degree F i / (F.card:ℝ) ≤ P) (i : C) :
    1-P ≤ E (labels F R) (fun a => miss (bit id i a)) := by
  have U := uniform_law hF
  have v := SignalFamily.omission U i ((uniform_degree F i).trans_le (bound i))
  unfold labels
  rw [formula]
  apply v.trans
  apply mono U
  intro a
  by_cases h : i ∈ a.val <;> simp [bit,trace,miss,h]
  split <;> norm_num

omit [Fintype C] in
lemma identify (a b : Finset C) (s : a ⊆ R) (t : b ⊆ R)
    (h : ∀ i ∈ R.toList, bit id i a = bit id i b) : a=b := by
  ext i
  by_cases k : i ∈ R
  · simpa [bit] using h i (by simpa)
  · simp [show i ∉ a from fun x => k (s x),show i ∉ b from fun x => k (t x)]

def lossRate (P : ℝ) := CommonParabola.cap (1-P)/log 2

theorem loss (hF : 0 < F.card) (hP : P ≤ 1/2) (bound : ∀ i, degree F i / (F.card:ℝ) ≤ P) :
    K F R-D F R ≤ R.card*lossRate P := by
  have W : Law (labels F R) := law (uniform_law hF) _
  have U : ∀ i (a b : Finset C), bit id i (a ∪ b) = (bit id i a && bit id i b) := by
    intro i a b; simp [bit,mem_union]
  have t := CommonLoss.bound W (show 1/2 ≤ 1-P by linarith) U (omission hF bound)
    R.toList (T:=fun a => a ⊆ R) included (united hF) identify
  rw [length_toList] at t
  unfold K D bits lossRate
  rw [← sub_div,← mul_div_assoc,div_le_div_iff_of_pos_right CommonBinary.ln]
  exact t

theorem size (hF : 0 < F.card) : K F R ≤ R.card := by
  have W : Law (labels F R) := law (uniform_law hF) _
  have t := input_bound W (F:=R.powerset) (by simp) (l:=fun _ => ()) (X:=id)
    (fun s hs => mem_powerset.mpr (included s hs)) (fun _ _ _ eq => eq)
  unfold bits capacity SignalCap.size at t
  rw [CommonLoss.trivial W,zero_div,sub_zero,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
     log_pow,mul_div_cancel_right₀ _ CommonBinary.ln.ne'] at t
  exact t

theorem count (hF : 0 < F.card) (closed : SignalFamily.Closed F) (cov : covered F R r)
    (bound : ∀ i, degree F i / (F.card:ℝ) ≤ P) (hP : P ≤ 1/2) (extra : 0 < (Rᶜ).card)
    (large : (R.card:ℝ) ≤ capacity F) :
    (1-2*P)*(capacity F-R.card)+(capacity F-R.card)^2/(Rᶜ).card ≤ R.card*lossRate P := by
  have d := (CommonBlocks.square hF closed cov bound extra).trans (loss hF hP bound)
  have a := sub_le_sub_left (size (R:=R) hF) (capacity F)
  apply le_trans _ d
  exact add_le_add (mul_le_mul_of_nonneg_left a (by linarith only [hP]))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr large) a 2) (by positivity))

end Frankl.CommonCount
