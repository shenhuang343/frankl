module
public import Frankl.SignalSplit

/-!
# The available unions at one node

The local upper capacity is log cardinality. The two children of a
union split this set disjointly. We prove the corresponding potential
drop for any supported pair law.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalCap
open Real Finset SignalMean SignalSplit
open scoped Classical

variable {Ω A I : Type*}

def size (s : Finset Ω) := log (s.card:ℝ)
def slice (s : Finset Ω) (c : Ω → Bool) (t : Bool) := s.filter (fun o => c o = t)
def next (F : I → I → Finset Ω) (c : Ω → Bool) (i j : I × Bool) :=
  slice (F i.1 j.1) c (i.2 && j.2)
def cap (F : I → I → Finset Ω) (i j : I) := size (F i j)
def mix (z a b : ℝ) := z*a+(1-z)*b
def lower (F : I → I → Finset Ω) (c : Ω → Bool) (z : I → I → ℝ) (i j : I) :=
  mix (z i j) (size (slice (F i j) c true)) (size (slice (F i j) c false))

lemma size_nonneg (s : Finset Ω) : 0 ≤ size s := by
  unfold size
  rcases (Nat.zero_le s.card).eq_or_lt with h|h
  · simp [← h]
  · exact log_nonneg (by exact_mod_cast h)

lemma children (s : Finset Ω) (c : Ω → Bool) :
    (slice s c true).card + (slice s c false).card = s.card := by
  simpa [slice] using card_filter_add_card_filter_not (s := s) (fun o => c o = true)

lemma split_log {s : Finset Ω} {c : Ω → Bool} {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (u : 0 < z → (slice s c true).Nonempty)
    (v : z < 1 → (slice s c false).Nonempty) :
    mix z (size (slice s c true)) (size (slice s c false)) + binEntropy z ≤ size s := by
  let n (r : Bool) : ℝ := ((slice s c r).card:ℝ)
  let m (r : Bool) := if r then z else 1-z
  have a : ∀ r, 0 ≤ m r := by
    rintro (_|_)
    · exact sub_nonneg.mpr hz.2
    · exact hz.1
  have b : ∀ r, 0 ≤ n r := fun _ => Nat.cast_nonneg _
  have d : ∀ r, 0 < m r → 0 < n r := by
    rintro (_|_) h
    · exact Nat.cast_pos.mpr (card_pos.mpr (v (sub_pos.mp h)))
    · exact Nat.cast_pos.mpr (card_pos.mpr (u h))
  have t := Information.log_sum a b d
  have e : ∑ r, m r = 1 := by simp [m]
  have f : ∑ r, n r = (s.card:ℝ) := by
    rw [Fintype.sum_bool]
    unfold n
    exact_mod_cast children s c
  rw [e,f,Fintype.sum_bool] at t
  simp only [n,m,Information.term,log_one,Bool.false_eq_true,ite_false,ite_true] at t
  simp only [size,mix,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  linarith only [t]

variable [Fintype I]

lemma pair_child (F : I → I → Finset Ω) (c : Ω → Bool) (w x : I → ℝ) :
    pair (child w x) (cap (next F c)) = pair w (lower F c (fun i j => x i*x j)) := by
  unfold pair
  rw [child_mean]
  apply congrArg (E w)
  funext i
  rw [child_mean,child_mean,← SignalMean.mul,← SignalMean.mul,← SignalMean.add]
  apply congrArg (E w)
  funext j
  simp only [cap,next,lower,mix,Bool.true_and,Bool.false_and]
  ring

lemma pair_average (F : I → I → Finset Ω) (c : Ω → Bool) (w x y : I → ℝ)
    (z : I → I → ℝ) (hz : ∀ i j, (x i*x j+y i*y j)/2=z i j) :
    (pair (child w x) (cap (next F c))+pair (child w y) (cap (next F c)))/2 =
      pair w (lower F c z) := by
  rw [pair_child,pair_child,div_eq_inv_mul,← pair_add,← pair_const]
  apply congrArg (pair w)
  funext i j
  unfold lower mix
  rw [← hz i j]
  ring

lemma pair_restrict {w : I → ℝ} (hw : Law w) {g h : I → I → ℝ}
    (k : ∀ i j, 0 < w i → 0 < w j → g i j ≤ h i j) : pair w g ≤ pair w h := by
  apply sum_le_sum
  intro i _
  rcases (hw.pos i).eq_or_lt with a|a
  · simp [← a]
  apply mul_le_mul_of_nonneg_left _ a.le
  apply sum_le_sum
  intro j _
  rcases (hw.pos j).eq_or_lt with b|b
  · simp [← b]
  exact mul_le_mul_of_nonneg_left (k i j a b) b.le

variable [Fintype A]

def Contains (μ : A → ℝ) (f : A → I) (J : A → A → Ω) (F : I → I → Finset Ω) :=
  ∀ a b, 0 < μ a → 0 < μ b → J a b ∈ F (f a) (f b)

def Compatible (J : A → A → Ω) (b : A → Bool) (c : Ω → Bool) :=
  ∀ u v, c (J u v) = (b u && b v)

variable {μ : A → ℝ} {f : A → I} {J : A → A → Ω} {F : I → I → Finset Ω}
    {b : A → Bool} {c : Ω → Bool}

omit [Fintype I] [Fintype A] in
lemma step (h : Contains μ f J F) (g : Compatible J b c) :
    Contains μ (refineBy f b) J (next F c) :=
  fun a t ha ht => mem_filter.mpr ⟨h a t ha ht,g a t⟩

lemma supporting (p : Law μ) (h : Contains μ f J F) (g : Compatible J b c)
    {i j : I} (hi : 0 < push μ f i) (hj : 0 < push μ f j)
    {r s : Bool} (u : 0 < (if r then forecast μ f b i else 1-forecast μ f b i))
    (v : 0 < (if s then forecast μ f b j else 1-forecast μ f b j)) :
    (slice (F i j) c (r && s)).Nonempty := by
  have a : 0 < child (push μ f) (forecast μ f b) (i,r) := mul_pos hi u
  have a' : 0 < child (push μ f) (forecast μ f b) (j,s) := mul_pos hj v
  rw [refine_eq p] at a a'
  obtain ⟨l,hl,pl⟩ := witness a
  obtain ⟨m,hm,pm⟩ := witness a'
  have z := step h g l m pl pm
  rw [hl,hm] at z
  exact ⟨J l m,z⟩


lemma drop (p : Law μ) (h : Contains μ f J F) (g : Compatible J b c)
    {w : I → ℝ} (hw : Law w) (supp : ∀ i, 0 < w i → 0 < push μ f i) {z : I → I → ℝ}
    (hz : ∀ i j, forecast μ f b i * forecast μ f b j ≤ z i j ∧
      z i j ≤ forecast μ f b i ∧ z i j ≤ forecast μ f b j) :
    pair w (lower F c z) + pair w (fun i j => binEntropy (z i j)) ≤ pair w (cap F) := by
  rw [← pair_add]
  apply pair_restrict hw
  intro i j hi hj
  have l := interval p f b i
  have r := interval p f b j
  obtain ⟨a,v,y⟩ := hz i j
  have k (r s : Bool) := supporting p h g (supp i hi) (supp j hj) (r:=r) (s:=s)
  apply split_log (show z i j ∈ Set.Icc (0:ℝ) 1 from
    ⟨le_trans (mul_nonneg l.1 r.1) a,v.trans l.2⟩)
  · intro w
    exact k (r := true) (s := true) (w.trans_le v) (w.trans_le y)
  · intro w
    rcases l.2.eq_or_lt with lt|lt
    · have t := sub_pos.mpr (show forecast μ f b j < 1 by rw [lt,one_mul] at a; exact a.trans_lt w)
      exact k (r := true) (s := false) (by simp [lt]) t
    · rcases r.1.eq_or_lt with rt|rt
      · exact k (r := false) (s := false) (sub_pos.mpr lt) (by simp [← rt])
      · exact k (r := false) (s := true) (sub_pos.mpr lt) rt

lemma independent_drop (p : Law μ) (h : Contains μ f J F) (g : Compatible J b c) :
    pair (push μ (refineBy f b)) (cap (next F c)) +
      pair (push μ f) (iidH (forecast μ f b)) ≤ pair (push μ f) (cap F) := by
  rw [← refine_eq p,pair_child]
  apply drop p h g (law p f) (fun _ h => h)
  intro i j
  have u := interval p f b i
  have v := interval p f b j
  exact ⟨le_rfl,mul_le_of_le_one_right u.1 v.2,mul_le_of_le_one_left v.1 u.2⟩

end Frankl.SignalCap
