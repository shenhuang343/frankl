module
public import Frankl.CommonFamily

/-!
# Columns below a set of representatives

A row records its intersection with a fixed set R of representatives.
Every point in a row must force the presence of its representative.
The remaining labels are counted by the entropy of the union of two
independent traces. No product structure on rows is assumed.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonBlocks
open Real Finset SignalSplit SignalMean SignalFamily SignalCap SignalTree
open CommonBudget CommonFamily CommonTree
open scoped Classical

variable {C : Type} [Fintype C] [DecidableEq C]

def trace (R a : Finset C) := a ∩ R
def labels (F : Finset (Finset C)) (R : Finset C) :=
  push (uniform F) (fun a => trace R a.val)
def K (F : Finset (Finset C)) (R : Finset C) := bits (labels F R)
def D (F : Finset (Finset C)) (R : Finset C) :=
  bits (merged (labels F R) (fun a b => a ∪ b))
def covered (F : Finset (Finset C)) (R : Finset C) (r : C → C) :=
  ∀ a ∈ F, ∀ i ∈ a, r i ∈ trace R a
def flag (r : C → C) (i : C) (s : Finset C) : ℝ := if r i ∈ s then 0 else 1

variable {F : Finset (Finset C)} {R : Finset C} {r : C → C} {P : ℝ}

omit [Fintype C] in
lemma trace_union (R a b : Finset C) : trace R (a ∪ b) = trace R a ∪ trace R b := by
  ext i
  simp [trace]
  tauto

omit [Fintype C] in
lemma tests (hF : 0 < F.card) (cov : covered F R r) (bound : ∀ i, degree F i / (F.card:ℝ) ≤ P) :
    Tests (uniform F) (fun a b => a.val ∪ b.val) (fun a => trace R a.val)
      (bit (fun a => a.val)) (bit id) (flag r) 0 (1-P) := by
  have p := uniform_law hF
  constructor
  · intro i a b; simp [bit,mem_union]
  · intro i
    exact SignalMean.nonneg p fun a => by unfold miss; split <;> norm_num
  · intro i
    have v := omission p (r i) ((uniform_degree F (r i)).trans_le (bound _))
    apply v.trans
    apply mono p
    intro a
    by_cases h : r i ∈ a.val <;> simp [miss,flag,bit,trace,h]
    split <;> norm_num
  · intro i j
    unfold flag; split <;> simp
  · intro i a _ h
    by_contra e
    have x : i ∈ a.val := by simpa [bit] using e
    simp [flag,cov a.val a.property i x] at h

lemma read_rest (F : Finset (Finset C)) (R : Finset C) (a b : ↥F)
    (e : trace R a.val=trace R b.val)
    (bits : ∀ i ∈ (Rᶜ).toList, bit (fun r : ↥F => r.val) i a=bit (fun r => r.val) i b) :
    a=b := by
  apply Subtype.ext
  ext i
  by_cases h : i ∈ R
  · have p := congrArg (fun s => i ∈ s) e
    simpa [trace,h] using p
  · simpa [bit] using bits i (by simp [h])

omit [Fintype C] [DecidableEq C] in
private lemma incl {B : Type} (g : Finset C → B) {a : Finset C} {t : B}
    (a1 : a ∈ F) (a2 : g a=t) : a ∈ fibre F g t :=
  mem_filter.mpr ⟨a1,a2⟩

lemma output (hF : 0 < F.card) (closed : SignalFamily.Closed F) :
    pair (labels F R) (cap (fun i j => fibre F (trace R) (i ∪ j)))/log 2+D F R ≤ capacity F := by
  apply CommonBudget.output_bound (SignalSplit.law (uniform_law hF) _) F (trace R)
    (fun a b => a ∪ b)
  intro i j hi hj
  obtain ⟨a,rfl,_⟩ := witness hi
  obtain ⟨b,rfl,_⟩ := witness hj
  exact ⟨a.val ∪ b.val, incl _ (closed _ a.property _ b.property) (trace_union R _ _)⟩

theorem linear (hF : 0 < F.card) (closed : SignalFamily.Closed F) (cov : covered F R r)
    (bound : ∀ i, degree F i / (F.card:ℝ) ≤ P) (z : ℝ) :
    (1-2*P+2*z)*(capacity F-K F R) ≤ K F R-D F R+(Rᶜ).card*z^2 := by
  let L (a : ↥F) := trace R a.val
  let T (i j : Finset C) := fibre F (trace R) (i ∪ j)
  have h : Contains (uniform F) L (fun a b => a.val ∪ b.val) T :=
    fun a b _ _ => incl _ (closed _ a.property _ b.property) (trace_union R _ _)
  have u := CommonTree.bound (uniform_law hF) (tests hF cov bound)
    (square_choice 0 (1-P) z) (Rᶜ).toList h (read_rest F R)
  rw [zero_mul,add_zero,length_toList] at u
  have v : bits (uniform F) = capacity F := by unfold bits; rw [uniform_H hF]; rfl
  rw [v] at u
  change (2*(1-P)+2*z)*(capacity F-K F R) ≤
    pair (labels F R) (cap T)/log 2+(Rᶜ).card*z^2 at u
  have t := output (R:=R) hF closed
  unfold T at u
  linarith only [u,t]

theorem square (hF : 0 < F.card) (closed : SignalFamily.Closed F) (cov : covered F R r)
    (bound : ∀ i, degree F i / (F.card:ℝ) ≤ P) (extra : 0 < (Rᶜ).card) :
    (1-2*P)*(capacity F-K F R)+(capacity F-K F R)^2/(Rᶜ).card ≤ K F R-D F R := by
  have n : 0 < ((Rᶜ).card:ℝ) := by exact_mod_cast extra
  have u := linear hF closed cov bound ((capacity F-K F R)/(Rᶜ).card)
  field_simp at u ⊢
  linarith only [u]

end Frankl.CommonBlocks
