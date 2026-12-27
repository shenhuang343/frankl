module
public import Frankl.SignalCap

/-!
# Extend the latent history by one fair sign

Conditional on the history we use independent arms with the same law.
After extending the history their common marginal, averaged over signs,
must agree with the original partition weights.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalHistory
open Real SignalMean SignalSplit SignalCap SignalRoot SignalSharp
open scoped Classical

variable {I S : Type} [Fintype I] [Fintype S]

structure Data (w : I → ℝ) (v : S → ℝ) (u : S → I → ℝ) : Prop where
  sign : Law v
  live : ∀ s, 0 < v s
  arms : ∀ s, Law (u s)
  mean : ∀ i, E v (fun s => u s i) = w i

def tilt (k : ℝ) (x : I → ℝ) (r : Bool) (i : I) :=
  if r then x i-√k*x i*(1-x i) else x i+√k*x i*(1-x i)
def extend (v : S → ℝ) (s : S × Bool) := v s.1/2
def update (k : ℝ) (x : I → ℝ) (u : S → I → ℝ) (s : S × Bool) :=
  child (u s.1) (tilt k x s.2)

variable {w x : I → ℝ} {v : S → ℝ} {u : S → I → ℝ} {k t d : ℝ}

lemma extend_mean (v : S → ℝ) (g : S × Bool → ℝ) :
    E (extend v) g = E v (fun s => (g (s,true)+g (s,false))/2) := by
  unfold E
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  unfold extend
  ring

omit [Fintype I] in
lemma update_mean (m : ∀ i, E v (fun s => u s i) = w i) (k : ℝ) (x : I → ℝ)
    (j : I × Bool) : E (extend v) (fun s => update k x u s j) = child w x j := by
  obtain ⟨i,r⟩ := j
  rw [extend_mean]
  have h (s : S) :
      (update k x u (s,true) (i,r)+update k x u (s,false) (i,r))/2 =
        u s i * if r then x i else 1-x i := by
    cases r <;> simp [update,child,tilt] <;> ring
  simp only [h]
  rw [right,m i]
  rfl

lemma Data.support (a : Data w v u) (s : S) (i : I) (h : 0 < u s i) : 0 < w i := by
  rw [← a.mean i]
  exact Finset.sum_pos' (fun z _ => mul_nonneg (a.sign.pos z) ((a.arms z).pos _))
    ⟨s,Finset.mem_univ s,mul_pos (a.live s) h⟩

lemma Data.refine (a : Data w v u) (p : Parameters t k d)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) :
    Data (child w x) (extend v) (update k x u) := by
  have b (s : S × Bool) : 0 < extend v s := half_pos (a.live s.1)
  refine ⟨⟨fun s => (b s).le,?_⟩,b,?_,update_mean a.mean k x⟩
  · have h := extend_mean v (fun _ => 1)
    norm_num [E,a.sign.total] at h
    exact h
  · rintro ⟨s,r⟩
    apply child_law (a.arms s)
    intro i
    cases r
    · exact (valid_coin p (hx i)).2
    · exact (valid_coin p (hx i)).1

omit [Fintype S] in
lemma labels {B : Type} (l : I → B) (f : B → ℝ) (s : S × Bool) :
    E (update k x u s) (fun i => f (l i.1)) = E (u s.1) (fun i => f (l i)) :=
  keep (u s.1) (tilt k x s.2) (fun i => f (l i))

lemma domain (p : Parameters t k d) {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    a*b ≤ SignalKernel.R k a b ∧ SignalKernel.R k a b ≤ a ∧ SignalKernel.R k a b ≤ b := by
  have h : k ∈ Set.Icc (0:ℝ) (1/2) := ⟨p.coeff.1,p.coeff.2.le⟩
  rcases ha.1.eq_or_lt with o|o
  · simp [← o,SignalKernel.R,hb.1]
  rcases hb.1.eq_or_lt with b'|b'
  · simp [← b',SignalKernel.R,ha.1]
  rcases ha.2.eq_or_lt with i|i
  · simp [i,SignalKernel.R,hb.2]
  rcases hb.2.eq_or_lt with j|j
  · simp [j,SignalKernel.R,ha.2]
  have r := SignalKernel.range h ⟨o,i⟩ ⟨b',j⟩
  have s := SignalKernel.range h ⟨b',j⟩ ⟨o,i⟩
  rw [SignalKernel.swap k b a] at s
  exact ⟨r.1,s.2.le,r.2.le⟩

def value {Ω : Type} (v : S → ℝ) (u : S → I → ℝ) (F : I → I → Finset Ω) :=
  E v (fun s => pair (u s) (cap F))

theorem shared_drop {A Ω : Type} [Fintype A] {μ : A → ℝ} {f : A → I}
    {J : A → A → Ω} {F : I → I → Finset Ω} {b : A → Bool} {c : Ω → Bool}
    (p : Parameters t k d) (P : Law μ) (a : Data (push μ f) v u)
    (h : Contains μ f J F) (g : Compatible J b c) :
    value (extend v) (update k (forecast μ f b) u) (SignalCap.next F c) +
      E v (fun s => pair (u s) (depH k (forecast μ f b))) ≤ value v u F := by
  let y := forecast μ f b
  let z i j := SignalKernel.R k (y i) (y j)
  have hz (i j : I) : (tilt k y true i * tilt k y true j +
      tilt k y false i * tilt k y false j)/2 = z i j :=
    sign_mean p.coeff.1 _ _
  unfold value
  rw [extend_mean,← SignalMean.add]
  apply mono a.sign
  intro s
  change (pair (child (u s) (tilt k y true)) _ +
    pair (child (u s) (tilt k y false)) _)/2 + _ ≤ _
  rw [pair_average F c (u s) _ _ z hz]
  exact drop P h g (a.arms s) (a.support s)
    (fun i j => domain p (interval P f b i) (interval P f b j))

end Frankl.SignalHistory
