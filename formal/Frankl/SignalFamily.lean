module
public import Frankl.SignalTree

/-!
# A frequency inequality for finite union-closed families

The label may be randomized. In each label cell a column either has
zero mass or occupies at least a beta fraction of the cell. We also
specialize to the ordinary uniform distribution and a constant label.
-/
@[expose] public section
noncomputable section
namespace Frankl.SignalFamily
open Real SignalMean SignalSplit SignalRoot SignalTree
open scoped Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

def Closed (F : Finset (Finset C)) :=
  ∀ r ∈ F, ∀ s ∈ F, r ∪ s ∈ F

def bit (X : A → Finset C) (i : C) (a : A) : Bool := decide (i ∉ X a)
def present (X : A → Finset C) (i : C) (a : A) : ℝ := if i ∈ X a then 1 else 0
def freq (μ : A → ℝ) (X : A → Finset C) (i : C) := E μ (present X i)
def incidence (μ : A → ℝ) (X : A → Finset C) (L : A → B) (i : C) :=
  push (fun a => μ a * present X i a) L
def mark (μ : A → ℝ) (X : A → Finset C) (L : A → B) (i : C) (j : B) : ℝ :=
  if incidence μ X L i j = 0 then 1 else 0

def Biased (μ : A → ℝ) (X : A → Finset C) (L : A → B) (β : ℝ) :=
  ∀ i j, incidence μ X L i j = 0 ∨ β*push μ L j ≤ incidence μ X L i j

variable {μ : A → ℝ} {X : A → Finset C} {L : A → B} {β P t k d : ℝ}
    {F : Finset (Finset C)}

omit [Fintype B] [Fintype C] in
lemma sure (p : Law μ) (i : C) (a : A) (pa : 0 < μ a) (e : mark μ X L i (L a)=1) :
    bit X i a = true := by
  by_contra h
  have g : i ∈ X a := by simpa [bit] using h
  have q : 0 < incidence μ X L i (L a) := by
    apply Finset.sum_pos'
    · intro r _
      split
      · exact mul_nonneg (p.pos r) (by unfold present; split <;> norm_num)
      · exact le_rfl
    · exact ⟨a,Finset.mem_univ a,by simp [present,g,pa]⟩
  simp [mark,q.ne'] at e

omit [Fintype C] in
lemma mass (h : Biased μ X L β) (hp : 0 < β) (i : C) (f : freq μ X i ≤ P)
    (p : Law μ) : 1-P/β ≤ E μ (fun a => mark μ X L i (L a)) := by
  have point (j : B) : β*(push μ L j-push μ L j*mark μ X L i j) ≤ incidence μ X L i j := by
    unfold mark
    split
    next z => simp [z]
    next z => simpa using (h i j).resolve_left z
  have u := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point j)
  have v : ∑ j, incidence μ X L i j = freq μ X i := by
    simpa [E,incidence,freq] using formula (fun a => μ a*present X i a) L (fun _ => 1)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,(law p L).total,← E,formula,v] at u
  rw [sub_le_comm,le_div_iff₀ hp]
  linarith only [u,f]

omit [Fintype C] in
lemma omission (p : Law μ) (i : C) (f : freq μ X i ≤ P) :
    1-P ≤ E μ (fun a => miss (bit X i a)) := by
  have b : (fun a => miss (bit X i a)) = fun a => 1-present X i a := by
    funext a
    by_cases h : i ∈ X a <;> simp [miss,bit,present,h]
  rw [b,SignalMean.sub,SignalMean.const p]
  exact sub_le_sub_left f _

omit [Fintype A] [Fintype C] in
lemma read_row {a r : A} (h : ∀ i, bit X i a = bit X i r) : X a = X r := by
  ext i
  simpa [bit] using h i

theorem family (param : Parameters t k d) (closed : Closed F) (p : Law μ)
    (rows : ∀ a, X a ∈ F) (separate : ∀ a r, L a = L r → X a = X r → a=r)
    (cap : ∀ i, freq μ X i ≤ P) (hp : 0 < β) (h : Biased μ X L β) :
    (2*(1-P)+2*d*(1-P/β)) * (Information.entropy μ - Information.entropy (push μ L)) ≤
      (1+d)*log F.card := by
  let j (a r : A) : ↥F := ⟨X a ∪ X r, closed _ (rows a) _ (rows r)⟩
  let c := bit (fun r : ↥F => r.val)
  have tests : Tests μ j L (bit X) c (mark μ X L) (1-P) (1-P/β) := by
    refine ⟨?_,fun i => omission p i (cap i), fun i => mass h hp i (cap i) p,
      ?_, fun i a => sure p i a⟩
    · intro i a r
      simp [j,c,bit,Finset.mem_union]
    · intro i row
      unfold mark
      split <;> simp
  have g := bound param p tests (fun a r e s => separate a r e (read_row s))
  simpa only [Fintype.card_coe] using g

def uniform (F : Finset (Finset C)) (_ : ↥F) := 1 / (F.card:ℝ)
def degree (F : Finset (Finset C)) (i : C) := (F.filter (fun r => i ∈ r)).card

omit [Fintype C] [DecidableEq C] in
lemma uniform_law (h : 0 < F.card) : Law (uniform F) := by
  have a : 0 < (F.card:ℝ) := by exact_mod_cast h
  refine ⟨fun _ => div_nonneg zero_le_one a.le, ?_⟩
  simp [uniform,Finset.sum_const,a.ne']

omit [Fintype C] [DecidableEq C] in
lemma uniform_H (h : 0 < F.card) : Information.entropy (uniform F) = log (F.card:ℝ) := by
  have a : 0 < (F.card:ℝ) := by exact_mod_cast h
  unfold Information.entropy uniform
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,
    ← mul_assoc,mul_div_cancel₀ _ a.ne']
  simp

omit [Fintype C] in
lemma uniform_degree (F : Finset (Finset C)) (i : C) :
    freq (uniform F) (fun r => r.val) i = degree F i / (F.card:ℝ) := by
  unfold freq E
  unfold uniform present
  rw [Finset.sum_coe_sort F (fun r => 1/(F.card:ℝ) * if i ∈ r then 1 else 0)]
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,degree]
  ring

theorem uniform_bias (param : Parameters t k d) (closed : Closed F) (hF : 0 < F.card)
    (L : ↥F → B) (cap : ∀ i, degree F i / (F.card:ℝ) ≤ P) (hp : 0 < β)
    (h : Biased (uniform F) (fun r => r.val) L β) :
    (2*(1-P)+2*d*(1-P/β)) * (log (F.card:ℝ) - Information.entropy (push (uniform F) L)) ≤
      (1+d)*log F.card := by
  have g := family param closed (uniform_law hF) (X := fun r => r.val)
    (fun a => a.property) (fun _ _ _ eq => Subtype.ext eq)
    (fun i => (uniform_degree F i).trans_le (cap i)) hp h
  rwa [uniform_H hF] at g


omit [Fintype B] in
theorem unlabelled (param : Parameters t k d) (closed : Closed F) (hF : 1 < F.card)
    (cap : ∀ i, degree F i / (F.card:ℝ) ≤ P) : (1-d)/2 ≤ P := by
  let L (_ : ↥F) := ()
  let j (a r : ↥F) : ↥F := ⟨a.val ∪ r.val, closed _ a.property _ r.property⟩
  let b := bit (fun r : ↥F => r.val)
  have hl : 0 < F.card := Nat.zero_lt_of_lt hF
  have law := uniform_law hl
  have T : Tests (uniform F) j L b b (fun _ _ => 0) (1-P) 0 := by
    refine ⟨?_,fun i => omission law i ((uniform_degree F i).trans_le (cap i)),?_,
      fun _ _ => Or.inl rfl,?_⟩
    · intro i a r; simp [j,b,bit,Finset.mem_union]
    · intro _; exact (SignalMean.const law (0:ℝ)).ge
    · intro i r _ h; exact absurd h zero_ne_one
  have g := bound param law T
    (fun _ _ _ s => Subtype.ext (read_row (X := fun r : ↥F => r.val) s))
  have e : Information.entropy (push (uniform F) L) = 0 := by
    have v := (SignalSplit.law law L).total
    simp only [Fintype.sum_unique] at v
    simp [Information.entropy,v]
  rw [e,uniform_H hl,Fintype.card_coe] at g
  apply le_of_mul_le_mul_right _ (log_pos (show (1:ℝ)<F.card by exact_mod_cast hF))
  linarith only [g]

theorem half (param : Parameters t k d) (closed : Closed F) (hF : 0 < F.card)
    (L : ↥F → B) (cap : ∀ i, degree F i / (F.card:ℝ) ≤ P)
    (h : Biased (uniform F) (fun r => r.val) L (1/2)) :
    (2-(4-2/(1+d))*P)*(log (F.card:ℝ)-Information.entropy (push (uniform F) L)) ≤
      log F.card := by
  have u := uniform_bias param closed hF L cap (by norm_num) h
  have a : 0 < 1+d := by linarith [param.min_d]
  apply le_of_mul_le_mul_left _ a
  rw [←mul_assoc]
  have r : (1+d)*(2-(4-2/(1+d))*P) = 2*(1-P)+2*d*(1-P/(1/2)) := by
    field_simp; ring
  rwa [r]

omit [Fintype B] in
theorem frequency [Nonempty C] (closed : Closed F) (hF : 1 < F.card) :
    ∃ i : C, 0.38288525996679779 < degree F i / (F.card:ℝ) := by
  obtain ⟨_,_,_,p⟩ := SignalRoot.exist
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ
    (fun j => (degree F j:ℝ)/F.card) Finset.univ_nonempty
  exact ⟨i,p.digits.1.1.trans_le (unlabelled p closed hF (fun j => m j (Finset.mem_univ _)))⟩

theorem label_frequency [Nonempty C] (closed : Closed F) (hF : 1 < F.card)
    (L : ↥F → B) (h : Biased (uniform F) (fun r => r.val) L (1/2)) :
    ∃ i : C, 0.42024650111937058 *
      (log (F.card:ℝ)-2*Information.entropy (push (uniform F) L)) ≤
      (degree F i / (F.card:ℝ))*log F.card := by
  obtain ⟨_,_,d,p⟩ := SignalRoot.exist
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ
    (fun j => (degree F j:ℝ)/F.card) Finset.univ_nonempty
  have hl : 0 < F.card := Nat.zero_lt_of_lt hF
  have u := half p closed hl L (fun j => m j (Finset.mem_univ _)) h
  let w := push (uniform F) L
  have hw := SignalSplit.law (uniform_law hl) L
  have a : 0 ≤ Information.entropy w := by
    apply neg_nonneg.mpr
    apply Finset.sum_nonpos
    intro r _
    have b : w r ≤ 1 := hw.total ▸ Finset.single_le_sum (f := w)
      (fun i _ => hw.pos i) (Finset.mem_univ r)
    exact mul_nonpos_of_nonneg_of_nonpos (hw.pos r) (log_nonpos (hw.pos r) b)
  let T := log (F.card:ℝ)
  let Q := (degree F i:ℝ) / F.card
  have pos : 0 < T := log_pos (by exact_mod_cast hF)
  have qa : 0 ≤ Q := by unfold Q; positivity
  have b : 0 < 4-2/(1+d) := by linarith [p.digits.2.1.2]
  refine ⟨i,?_⟩
  change 0.42024650111937058 * (T-2*Information.entropy w) ≤ Q*T
  change (2-(4-2/(1+d))*Q)*(T-Information.entropy w) ≤ T at u
  rcases le_total (T-2*Information.entropy w) 0 with r|r
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) r).trans (mul_nonneg qa pos.le)
  apply (mul_le_mul_of_nonneg_right p.digits.2.2.1.le r).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ b]
  linarith only [u,mul_nonneg (mul_nonneg b.le qa) a]

end Frankl.SignalFamily
