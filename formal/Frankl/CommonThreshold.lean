module
public import Frankl.CommonMean
public import Frankl.Slice

/-!
# Common thresholds as a finite probability space

Each positive width is one value of the next common signal. Its law
depends on the list of forecasts, not on the pair of sampled prefixes.
-/
@[expose] public section
noncomputable section
namespace Frankl.CommonThreshold
open Real Finset SignalSplit SignalMean SignalHistory
open scoped Classical

variable {I S T : Type} [Fintype I] [Fintype S] [Fintype T]

structure Rule (x : I → ℝ) (p : T → ℝ) (z : T → I → ℝ) : Prop where
  law : Law p
  pos : ∀ t, 0 < p t
  range : ∀ t i, z t i ∈ Set.Icc (0:ℝ) 1
  mean : ∀ i, E p (fun t => z t i) = x i
  both : ∀ i j, E p (fun t => z t i*z t j) = min (x i) (x j)

variable {x w : I → ℝ} {p : T → ℝ} {z : T → I → ℝ}

theorem exists_rule (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    ∃ (D : Finset ℝ) (p : ↥D → ℝ) (z : ↥D → I → ℝ), Rule x p z := by
  let B := insert (1:ℝ) (univ.image x)
  have interval (r : ℝ) (hr : r ∈ B) : r ∈ Set.Icc (0:ℝ) 1 := by
    rcases mem_insert.mp hr with k|k
    · rw [k]; exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp k
    exact hx i
  obtain ⟨u,pos,step,_⟩ := step_widths B (fun r h => (interval r h).1)
  let D := B.filter (fun t => 0 < u t)
  let p (t : ↥D) := u t.val
  let f (r : ℝ) (t : ↥D) : ℝ := if t.val ≤ r then 1 else 0
  have a (t : ↥D) : 0 < p t := (mem_filter.mp t.property).2
  have ave (r : ℝ) (hr : r ∈ B) : E p (f r) = r := by
    unfold E p f
    rw [sum_coe_sort D (fun t => u t * if t ≤ r then 1 else 0)]
    unfold D
    rw [sum_filter]
    refine Eq.trans (sum_congr rfl ?_) (step r hr)
    intro t ht
    by_cases e : 0 < u t
    · simp [e]
    · have v := le_antisymm (le_of_not_gt e) (pos t ht)
      simp [v]
  have inc (i : I) : x i ∈ B := mem_insert_of_mem (mem_image_of_mem x (mem_univ i))
  refine ⟨D,p,fun t i => f (x i) t,⟨fun t => (a t).le,?_⟩,a,?_,fun i => ave _ (inc i),?_⟩
  · have m : f 1 = fun _ => 1 := by
      funext t
      exact ite_eq_left (interval t.val (mem_filter.mp t.property).1).2
    have b := ave 1 (mem_insert_self _ _)
    rw [m] at b
    simpa [E] using b
  · intro t i
    unfold f
    split <;> norm_num
  · intro i j
    have b : min (x i) (x j) ∈ B := by
      rcases min_choice (x i) (x j) with e|e <;> rw [e] <;> exact inc _
    refine Eq.trans (congrArg (E p) ?_) (ave _ b)
    funext t
    simp only [f,le_min_iff]
    split <;> split <;> simp_all only [and_true,and_false,
      ite_true,ite_false,one_mul,zero_mul,mul_zero]

def weights (v : S → ℝ) (p : T → ℝ) (r : S × T) := v r.1*p r.2
def extend (u : S → I → ℝ) (z : T → I → ℝ) (r : S × T) := child (u r.1) (z r.2)

lemma weights_mean (v : S → ℝ) (p : T → ℝ) (g : S × T → ℝ) :
    E (weights v p) g = E v (fun s => E p (fun t => g (s,t))) := by
  unfold E
  rw [Fintype.sum_prod_type]
  simp only [weights,mul_sum,mul_assoc]

lemma exchange (p : T → ℝ) (w : I → ℝ) (f : T → I → ℝ) :
    E p (fun t => E w (f t)) = E w (fun i => E p (fun t => f t i)) := by
  simp only [E,Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

variable {v : S → ℝ} {u : S → I → ℝ}

lemma update (a : Data w v u) (r : Rule x p z) :
    Data (child w x) (weights v p) (extend u z) := by
  have b (s : S × T) : 0 < weights v p s := mul_pos (a.live s.1) (r.pos s.2)
  refine ⟨⟨fun s => (b s).le,?_⟩,b,fun s => child_law (a.arms s.1) (r.range s.2),?_⟩
  · have h := weights_mean v p (fun _ => 1)
    simpa [E,r.law.total,a.sign.total] using h
  · rintro ⟨i,t⟩
    rw [weights_mean]
    cases t
    · simp only [extend,child,Bool.false_eq_true,ite_false,SignalMean.mul,SignalMean.sub,
        SignalMean.const r.law,r.mean,SignalMean.right,a.mean]
    · simp only [extend,child,ite_true,SignalMean.mul,r.mean,SignalMean.right,a.mean]


open SignalCap CommonMean

variable {A Ω : Type}

lemma average (r : Rule x p z) (w : I → ℝ) (F : I → I → Finset Ω) (c : Ω → Bool) :
    E p (fun t => pair (child w (z t)) (cap (SignalCap.next F c))) =
      pair w (lower F c (fun i j => min (x i) (x j))) := by
  simp only [pair_child]
  unfold pair
  rw [exchange]
  apply congrArg (E w)
  funext i
  rw [exchange]
  apply congrArg (E w)
  funext j
  simp only [lower,mix,SignalMean.add,SignalMean.right,SignalMean.sub,
    SignalMean.const r.law,r.both]

variable [Fintype A] {μ : A → ℝ} {f : A → I} {J : A → A → Ω}
    {F : I → I → Finset Ω} {b : A → Bool} {c : Ω → Bool}

lemma decrease (P : Law μ) (a : Data (push μ f) v u)
    (h : Contains μ f J F) (g : Compatible J b c)
    (r : Rule (forecast μ f b) p z) :
    value (weights v p) (extend u z) (SignalCap.next F c) +
      E v (fun s => pair (u s) (minH (forecast μ f b)))*log 2 ≤ value v u F := by
  unfold value
  rw [weights_mean,← SignalMean.right,← SignalMean.add]
  apply mono a.sign
  intro s
  simp only [extend,average r]
  have q := interval P f b
  let t i j := min (forecast μ f b i) (forecast μ f b j)
  have d := SignalCap.drop P h g (a.arms s) (a.support s) (z:=t)
    (fun i j => ⟨le_min (mul_le_of_le_one_right (q i).1 (q j).2)
      (mul_le_of_le_one_left (q j).1 (q i).2),min_le_left _ _,min_le_right _ _⟩)
  have eq : pair (u s) (minH (forecast μ f b))*log 2 =
      pair (u s) (fun i j => binEntropy (t i j)) := by
    rw [mul_comm,← pair_const]
    apply congrArg (pair (u s))
    funext i j
    exact mul_div_cancel₀ _ CommonBinary.ln.ne'
  rw [eq]
  exact d

theorem gain (P : Law μ) (a : Data (push μ f) v u)
    (h : Contains μ f J F) (g : Compatible J b c)
    (r : Rule (forecast μ f b) p z) {m : I → ℝ}
    (hm : ∀ i, m i=0 ∨ (m i=1 ∧ forecast μ f b i=1))
    (mark : ∀ s, E (u s) m = E (push μ f) m) :
    localGain (push μ f) (forecast μ f b) m * log 2 +
    value (weights v p) (extend u z) (SignalCap.next F c) ≤ value v u F := by
  have d := common a.sign a.arms a.mean (interval P f b) hm mark
  rw [add_comm]
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right d CommonBinary.ln.le) _)
    (decrease P a h g r)

end Frankl.CommonThreshold
