module

public import Frankl.MinimumProjection

/-!
# Two proper bases above a common pair in every direction
-/
@[expose] public section
namespace Frankl.TwoBases
open Finset LocalWeights WeakBias BasePattern JointRow TwoMarks EdgeSignature SixEdges MinimumProjection

variable {α : Type*} [DecidableEq α] {F G H K : Finset (Finset α)}
  {X Y U V T W : Finset α} {a b c i j k x : α}

variable {P : Finset (Finset α)} {A B C L M N : Finset α} {y z : α} {D : ℕ}

lemma complementary_counts (P : Finset (Finset α)) (y : α) :
    degree P y + #(without P y) = #P :=
  card_filter_add_card_filter_not (s := P) (fun X => y ∈ X)

/-- Break ties between projected maxima by the number of bases containing them. -/
theorem choose_peak (g : Global F D) (i : α) :
    ∃ y, Peak F i y D ∧ ∀ z, Peak F i z D →
      degree (bases F i) y ≤ degree (bases F i) z := by
  classical
  let G := dropCol F i
  let T := G.biUnion id
  let K := T.filter (fun z => Peak F i z D)
  have mem (w : α) (p : Peak F i w D) : w ∈ K := by
    have a := p.abundant
    have b := g.size
    have c := edge_le p
    have d := SixEdges.count F i
    obtain ⟨X,hx⟩ := card_pos.mp (show 0 < degree G w by unfold G; omega)
    obtain ⟨hx,xw⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨X,hx,xw⟩,p⟩
  obtain ⟨v,p⟩ := pick_peak g.hc g.size (by have := g.big; omega) g.cap g.small (positive g i)
  obtain ⟨w,hw,h⟩ := exists_min_image K (degree (bases F i)) ⟨v,mem v p⟩
  exact ⟨w,(mem_filter.mp hw).2,fun z pz => h z (mem z pz)⟩

/-- A largest row missing two points, provided some base misses the second. -/
lemma co_base (hc : Joined F) (ok : (without (bases F i) y).Nonempty) :
    ∃ B ∈ without (bases F i) y, ∀ X ∈ without F i, y ∉ X → X ⊆ B := by
  obtain ⟨B,hb,big⟩ := exists_max_image _ card ok
  refine ⟨B,hb,fun X hx n => ?_⟩
  obtain ⟨b,t⟩ := missing.mp hb
  have p := (mem_filter.mp (BasePattern.join hc b hx)).1
  have c := big _ (missing.mpr ⟨p,fun h => (mem_union.mp h).elim n t⟩)
  exact union_eq_right.mp (eq_of_subset_of_card_le subset_union_right c).symm

lemma in_top (p : Peak F i y D) (top : ∀ X ∈ without F i, X ⊆ M) (ne : z ≠ i)
    (h : D - #(bases F i) < degree (dropCol F i) z) : z ∈ M := by
  by_contra no
  have zero (A : Finset (Finset α)) (sub : A ⊆ without F i) : degree A z = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro u
    obtain ⟨Y,hy⟩ := card_pos.mp u
    obtain ⟨b,t⟩ := mem_filter.mp hy
    exact no (top _ (sub b) t)
  have := zero (single F i) sdiff_subset
  have := zero (bases F i) (filter_subset _ _)
  have := unpaired F i z
  have := p.cap i
  have := SixEdges.loss F ne
  omega

/-- Points lying outside both chosen bases occur strictly less often among
    the bases than the chosen maximum does. -/
lemma outside_count (pB : B ∈ bases F i) (yb : y ∈ B)
    (c : ∀ X ∈ without F i, y ∉ X → X ⊆ C)
    (xb : x ∉ B) (xc : x ∉ C) : degree (bases F i) x < degree (bases F i) y := by
  change #(Marked (bases F i) x) < #(Marked (bases F i) y)
  apply card_lt_card
  constructor
  · intro X hx
    obtain ⟨px,u⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨px,by by_contra ny; exact xc (c X (mem_filter.mp px).1 ny u)⟩
  · intro rev
    exact xb (mem_filter.mp (rev (mem_filter.mpr ⟨pB,yb⟩))).2

lemma outside_loss (p : Peak F i y D)
    (best : ∀ z, Peak F i z D → degree (bases F i) y ≤ degree (bases F i) z)
    (ne : x ≠ i) (less : degree (bases F i) x < degree (bases F i) y) :
    degree F x + 2 ≤ degree F y := by
  have a := SixEdges.loss F p.ne
  have b := p.high x
  have c := SixEdges.loss F ne
  by_contra bad
  have eq : degree (dropCol F i) y = degree (dropCol F i) x := by omega
  have px : Peak F i x D :=
    ⟨p.hc,p.size,p.cap,p.small,ne,fun v => (p.high v).trans eq.le,eq ▸ p.abundant⟩
  exact less.not_ge (best x px)

lemma common_count (pm : M ∈ P) (ym : y ∈ M) (zm : z ∈ M) :
    #P + 1 ≤ degree P y + degree P z + #(without (without P y) z) := by
  have less : degree (without P y) z < degree P z := by
    change #(Marked (without P y) z) < #(Marked P z)
    apply card_lt_card
    constructor
    · intro X hx
      obtain ⟨hx,hz⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(missing.mp hx).1,hz⟩
    · intro rev
      exact (missing.mp (mem_filter.mp (rev (mem_filter.mpr ⟨pm,zm⟩))).1).2 ym
  have := complementary_counts P y
  have := complementary_counts (without P y) z
  omega

def CommonPair (P : Finset (Finset α)) (B C : Finset α) : Prop :=
  ∃ A ∈ P, ∃ L ∈ P, A ≠ L ∧ A ⊂ B ∧ A ⊂ C ∧ L ⊂ B ∧ L ⊂ C

lemma common_pair (pC : C ∈ bases F i)
    (yb : y ∈ B) (yc : y ∉ C)
    (b : ∀ X ∈ without F i, z ∉ X → X ⊆ B)
    (c : ∀ X ∈ without F i, y ∉ X → X ⊆ C)
    (many : 3 ≤ #(without (bases F i) y))
    (both : 2 ≤ #(without (without (bases F i) y) z)) :
    CommonPair (bases F i) B C := by
  let K := (without (without (bases F i) y) z).erase C
  have size : 1 < #K := by
    by_cases zc : z ∈ C
    · have no : C ∉ without (without (bases F i) y) z := fun h => (missing.mp h).2 zc
      unfold K
      rw [erase_eq_of_notMem no]
      omega
    · have eq : without (without (bases F i) y) z = without (bases F i) y := by
        apply Subset.antisymm (filter_subset _ _)
        intro X hx
        obtain ⟨px,ny⟩ := missing.mp hx
        exact missing.mpr ⟨hx,fun e => zc (c X (mem_filter.mp px).1 ny e)⟩
      unfold K
      rw [eq,card_erase_of_mem (missing.mpr ⟨pC,yc⟩)]
      omega
  have facts (X : Finset α) (hx : X ∈ K) : X ∈ bases F i ∧ X ⊂ B ∧ X ⊂ C := by
    obtain ⟨ne,h⟩ := mem_erase.mp hx
    obtain ⟨py,nz⟩ := missing.mp h
    obtain ⟨px,ny⟩ := missing.mp py
    have q := (mem_filter.mp px).1
    exact ⟨px,⟨b _ q nz,fun sub => ny (sub yb)⟩,
      ⟨c _ q ny,fun sub => ne (Subset.antisymm (c _ q ny) sub)⟩⟩
  obtain ⟨A,hA,L,hL,ne⟩ := one_lt_card.mp size
  exact ⟨A,(facts A hA).1,L,(facts L hL).1,ne,(facts A hA).2.1,
    (facts A hA).2.2,(facts L hL).2.1,(facts L hL).2.2⟩

/-- The chosen bases are maxima for two different pairs of missing columns.
    Their union covers the columns of degrees D and D-1 other than i. -/
structure Cover (F : Finset (Finset α)) (i y z : α) (B C M : Finset α) (D : ℕ) : Prop where
  peak : Peak F i y D
  best : ∀ v, Peak F i v D → degree (bases F i) y ≤ degree (bases F i) v
  mx : M ∈ bases F i
  top : ∀ X ∈ without F i, X ⊆ M
  pb : B ∈ bases F i
  pc : C ∈ bases F i
  bm : B ⊂ M
  cm : C ⊂ M
  yb : y ∈ B
  yc : y ∉ C
  zb : z ∉ B
  zi : z ≠ i
  b : ∀ X ∈ without F i, z ∉ X → X ⊆ B
  c : ∀ X ∈ without F i, y ∉ X → X ⊆ C
  rich : D - #(bases F i) + (D - degree (dropCol F i) y) < degree (dropCol F i) z
  lower : CommonPair (bases F i) B C
  count : #(bases F i) + 1 ≤ degree (bases F i) y + degree (bases F i) z +
    #(without (without (bases F i) y) z)
  loss : ∀ x, x ≠ i → x ∉ B ∪ C → degree F x + 2 ≤ degree F y

theorem cover (g : Global F D) (i : α) :
    ∃ y z B C M, Cover F i y z B C M D := by
  obtain ⟨y,p,best⟩ := choose_peak g i
  obtain ⟨le,lt⟩ := balance p
  have k := edge_le p
  have l := MinimumProjection.two p
  have co := complementary_counts (bases F i) y
  obtain ⟨M,pm,top⟩ := choose_top p.hc (card_pos.mp (by omega : 0 < #(bases F i)))
  have ym := (inside p pm top).1
  obtain ⟨X,hx,yx,z,zx,rich⟩ := witness_missed p
  have zi : z ≠ i := by
    intro zi
    subst z
    rw [no_axis] at rich
    omega
  have zm := in_top p top zi (by omega)
  have hz := SixEdges.loss F zi
  have cz := complementary_counts (bases F i) z
  have ub := p.cap z
  obtain ⟨B,hb,b⟩ := co_base p.hc (card_pos.mp (show 0 < #(without (bases F i) z) by omega))
  obtain ⟨C,hc,c⟩ := co_base p.hc (card_pos.mp (show 0 < #(without (bases F i) y) by omega))
  obtain ⟨pb,zb⟩ := missing.mp hb
  obtain ⟨pc,yc⟩ := missing.mp hc
  have yb := b X (mem_sdiff.mp hx).1 zx yx
  have count := common_count pm ym zm
  have pair := common_pair pc yb yc b c (by omega) (by omega)
  refine ⟨y,z,B,C,M,p,best,pm,top,pb,pc,⟨top B (mem_filter.mp pb).1,fun h => zb (h zm)⟩,
    ⟨top C (mem_filter.mp pc).1,fun h => yc (h ym)⟩,yb,yc,zb,zi,b,c,rich,pair,count,?_⟩
  intro x xi no
  exact outside_loss p best xi (outside_count pb yb c
    (fun xb => no (mem_union_left _ xb)) (fun xc => no (mem_union_right _ xc)))

/-- With only two marked bases the alternative is a chain or a fork. -/
theorem fork_of_two (h : Cover F i y z B C M D) (j : degree (bases F i) y = 2) :
    C ⊂ B ∨ (B ∪ C = M ∧ z ∈ C) := by
  by_cases zc : z ∈ C
  · right
    refine ⟨?_,zc⟩
    have pb : B ∈ Marked (bases F i) y := mem_filter.mpr ⟨h.pb,h.yb⟩
    have pm : M ∈ Marked (bases F i) y :=
      mem_filter.mpr ⟨h.mx,(subset_of_ssubset h.bm) h.yb⟩
    have eq : Marked (bases F i) y = {B,M} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset pb (singleton_subset_iff.mpr pm)
      · change degree (bases F i) y ≤ _
        have ne : B ≠ M := ne_of_ssubset h.bm
        simp [ne,j]
    have bm : B ∪ C ∈ Marked (bases F i) y := mem_filter.mpr
      ⟨(mem_filter.mp (BasePattern.join h.peak.hc h.pc (mem_filter.mp h.pb).1)).1,
        mem_union_left _ h.yb⟩
    rw [eq,mem_insert,mem_singleton] at bm
    exact bm.resolve_left (fun e => h.zb (e ▸ mem_union_right B zc))
  · exact Or.inl ⟨h.b C (mem_filter.mp h.pc).1 zc,fun sub => h.yc (sub h.yb)⟩

/-- If the two maxima are nested, z itself has the stronger deficit. -/
theorem chain_loss (h : Cover F i y z B C M D) (zc : z ∉ C) :
    C ⊂ B ∧ degree F z + 2 ≤ degree F y :=
  ⟨⟨h.b C (mem_filter.mp h.pc).1 zc,fun sub => h.yc (sub h.yb)⟩,
    h.loss z h.zi (fun u => (mem_union.mp u).elim h.zb zc)⟩

/-- A point of degree at least D minus one is covered. -/
theorem near (h : Cover F i y z B C M D) (ne : x ≠ i)
    (deg : D ≤ degree F x + 1) : x ∈ B ∪ C := by
  by_contra no
  have := h.peak.cap y
  have := h.loss x ne no
  omega

/-- An arbitrary weighted ground set excluding the deleted coordinate. -/
def value (V : Finset α) (w : α → ℝ) (A : Finset α) :=
  ∑ x ∈ V, if x ∈ A then w x else 0

lemma monotone_value {w : α → ℝ} (pos : ∀ x ∈ V, 0 ≤ w x) (sub : A ⊆ B) :
    value V w A ≤ value V w B := by
  apply sum_le_sum
  intro x hx
  by_cases h : x ∈ A
  · simp [h,sub h]
  rw [ite_eq_right h]
  split
  · exact pos x hx
  · exact le_rfl

/-- Here k may be as large as the deficit of y plus two. -/
theorem weighted (h : Cover F i y z B C M D) (ni : i ∉ V)
    {w : α → ℝ} (pos : ∀ x ∈ V, 0 ≤ w x)
    {k : ℕ} (hk : k ≤ D - degree F y + 2) :
    (k : ℝ) * ((∑ x ∈ V, w x) + value V w (B ∩ C)) ≤
    (k : ℝ) * (value V w B + value V w C) +
    ∑ x ∈ V, w x * ((D - degree F x : ℕ) : ℝ) := by
  unfold value
  rw [← sum_add_distrib,← sum_add_distrib, mul_sum, mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have nn := mul_nonneg (pos x hx) (Nat.cast_nonneg (α := ℝ) (D - degree F x))
  by_cases xb : x ∈ B
  · by_cases xc : x ∈ C <;> simp [xb,xc,nn]
  by_cases xc : x ∈ C
  · simp [xb,xc,nn]
  have a := h.loss x (fun e => ni (e ▸ hx)) (fun u => (mem_union.mp u).elim xb xc)
  have b := h.peak.cap y
  have r : k ≤ D - degree F x := by omega
  simpa [xb,xc,mul_comm] using
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r : (k : ℝ) ≤ (D - degree F x : ℕ)) (pos x hx)

theorem four_rows (h : Cover F i y z B C M D) (ni : i ∉ V)
    {w : α → ℝ} (pos : ∀ x ∈ V, 0 ≤ w x) :
    ∃ A ∈ bases F i, ∃ L ∈ bases F i,
    A ≠ L ∧ A ⊂ B ∧ A ⊂ C ∧ L ⊂ B ∧ L ⊂ C ∧
    2 * (∑ x ∈ V, w x) + value V w A + value V w L ≤
    2 * (value V w B + value V w C) + ∑ x ∈ V, w x * ((D - degree F x : ℕ) : ℝ) := by
  obtain ⟨A,pa,L,pl,ne,ab,ac,lb,lc⟩ := h.lower
  refine ⟨A,pa,L,pl,ne,ab,ac,lb,lc,?_⟩
  have a := monotone_value pos (subset_inter (subset_of_ssubset ab) (subset_of_ssubset ac))
  have b := monotone_value pos (subset_inter (subset_of_ssubset lb) (subset_of_ssubset lc))
  have c := weighted h ni pos (show 2 ≤ D - degree F y + 2 by omega)
  norm_num at c
  linarith only [a,b,c]

/-- Simultaneous omissions, after removing the possible coincidence with C. -/
theorem common_omissions (h : Cover F i y z B C M D) :
    2 + (D - degree F y) + (D - degree F z) ≤
      #(((without (without (bases F i) y) z).erase C)) + (if z ∈ C then 0 else 1) := by
  have p := h.peak
  have := SixEdges.loss F p.ne
  have := SixEdges.loss F h.zi
  have := h.rich
  have := edge_le p
  have := p.cap y
  have := p.cap z
  have := h.count
  by_cases zc : z ∈ C
  · have no : C ∉ without (without (bases F i) y) z := fun x => (missing.mp x).2 zc
    rw [erase_eq_of_notMem no, ite_eq_left zc]
    omega
  · have yes : C ∈ without (without (bases F i) y) z :=
      missing.mpr ⟨missing.mpr ⟨h.pc,h.yc⟩,zc⟩
    rw [card_erase_of_mem yes, ite_eq_right zc]
    omega

theorem implies_both (h : Cover F i y z B C M D) (no : x ∉ B ∪ C)
    (mem : X ∈ without F i) (xx : x ∈ X) : y ∈ X ∧ z ∈ X := by
  exact ⟨by_contra fun n => no (mem_union_right _ (h.c _ mem n xx)),
    by_contra fun n => no (mem_union_left _ (h.b _ mem n xx))⟩

theorem strict_drop (h : Cover F i y z B C M D) (no : x ∉ B ∪ C) (ne : x ≠ i) :
    degree (dropCol F i) x < degree (dropCol F i) y ∧
    degree (bases F i) x < degree (bases F i) y := by
  have a := outside_count h.pb h.yb h.c
    (fun xb => no (mem_union_left _ xb)) (fun xc => no (mem_union_right _ xc))
  refine ⟨lt_of_le_of_ne (h.peak.high x) ?_,a⟩
  intro eq
  have p := h.peak
  have px : Peak F i x D :=
    ⟨p.hc,p.size,p.cap,p.small,ne,fun v => (p.high v).trans eq.ge,eq.symm ▸ p.abundant⟩
  exact a.not_ge (h.best x px)

/-- If the loss of two is sharp, only B separates y from x on the bases. -/
theorem equal_case (h : Cover F i y z B C M D) (no : x ∉ B ∪ C) (ne : x ≠ i)
    (sharp : degree F x + 2 = degree F y) :
    Marked (bases F i) x = (Marked (bases F i) y).erase B := by
  obtain ⟨r,s⟩ := strict_drop h no ne
  have d := SixEdges.loss F ne
  have e := SixEdges.loss F h.peak.ne
  apply eq_of_subset_of_card_le
  · intro X hx
    obtain ⟨px,xx⟩ := mem_filter.mp hx
    refine mem_erase.mpr ⟨fun f => no (mem_union_left _ (f ▸ xx)),?_⟩
    exact mem_filter.mpr ⟨px,(implies_both h no (mem_filter.mp px).1 xx).1⟩
  have b : B ∈ Marked (bases F i) y := mem_filter.mpr ⟨h.pb,h.yb⟩
  rw [card_erase_of_mem b]
  change degree (bases F i) y - 1 ≤ degree (bases F i) x
  omega

end Frankl.TwoBases
