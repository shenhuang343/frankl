module

public import Mathlib.Topology.Order.Compact
public import Frankl.Support
public import Frankl.Collision

/-!
# Fractional deletion and complete coverage

Finite algebra in the intrinsic rate argument. We derive the equalities
on the support from optimality, with no probabilistic hypotheses. The
asymptotic entropy and interval arguments are separate.
-/

@[expose] public section
noncomputable section
namespace Frankl.Intrinsic
open Finset
open Frankl.Finite (Separated col avoid maximal)

lemma first_variation {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2*t*a+t^2*b) : 0 ≤ a := by
  by_contra! ha
  have hb : 0 < b := by linarith [h 1 (by norm_num) le_rfl]
  have hr : 0 < -a/b := div_pos (by linarith) hb
  let t := min 1 (-a/b)
  have tp : 0 < t := lt_min (by norm_num) hr
  have tb : t*b ≤ -a := (le_div_iff₀ hb).mp (min_le_right ..)
  have ht := mul_le_mul_of_nonneg_left tb tp.le
  linarith only [ht, mul_neg_of_pos_of_neg tp ha, h t tp (min_le_left ..)]

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {A : Finset (Finset ι)} {w : ι → ℝ} {i : ι}

def miss (X : Finset ι) (i : ι) : ℝ := if i ∈ X then 0 else 1

def deficit (w : ι → ℝ) (X : Finset ι) : ℝ := ∑ i, w i * miss X i

structure Optimal (A : Finset (Finset ι)) (w : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  minimum : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 →
      ∑ X ∈ A, deficit w X ^ 2 ≤ ∑ X ∈ A, deficit v X ^ 2

theorem optimal_exists [Nonempty ι] (A : Finset (Finset ι)) :
    ∃ w, Optimal A w := by
  let f := fun v : ι → ℝ => ∑ X ∈ A, deficit v X ^ 2
  have cont : Continuous f := by
    unfold f deficit
    exact continuous_finsetSum _ fun _ _ => Continuous.pow
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const) _
  let S := Set.Icc (0 : ι → ℝ) (fun _ => 1) ∩ {v | ∑ i, v i = 1}
  have valid (u : ι → ℝ) (hu : ∀ j, 0 ≤ u j) (ht : ∑ j, u j = 1) : u ∈ S := by
    refine ⟨⟨hu,fun j => ?_⟩,ht⟩
    change u j ≤ 1
    rw [← ht]
    exact single_le_sum (f := u) (fun z _ => hu z) (mem_univ j)
  have hn : S.Nonempty := by
    let i := Classical.arbitrary ι
    refine ⟨_,valid (fun j => if i=j then 1 else 0) ?_ ?_⟩
    · intro j
      split <;> norm_num
    · simp
  have hc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  obtain ⟨v,hv,low⟩ := hc.exists_isMinOn hn cont.continuousOn
  exact ⟨v,hv.1.1,hv.2,fun u hu ht => low (valid u hu ht)⟩

lemma deficit_nn (h : Optimal A w) (X : Finset ι) : 0 ≤ deficit w X := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (h.nn j) (by unfold miss; split <;> norm_num)

/-- Every omission frequency under the tilted law is at least its
weighted mean. Both sides still have the common normalizing factor. -/
theorem minimum_omission (h : Optimal A w) (i : ι) :
    ∑ X ∈ A, deficit w X ^ 2 ≤ ∑ X ∈ A, deficit w X * miss X i := by
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  let D (X : Finset ι) := miss X i - deficit w X
  apply first_variation (b := ∑ X ∈ A, D X ^ 2)
  intro t ht hu
  let v (j : ι) := (1-t)*w j + if i=j then t else 0
  have hn (j : ι) : 0 ≤ v j := by
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (h.nn j))
      (by split; exact ht.le; exact le_rfl)
  have hv : ∑ j, v j = 1 := by
    simp only [v,sum_add_distrib,← mul_sum,h.total]
    simp
  have hvx (X : Finset ι) : deficit v X = deficit w X + t * D X := by
    simp only [deficit, v, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    unfold D deficit
    ring
  have step := sub_nonneg.mpr (h.minimum v hn hv)
  rw [← sum_sub_distrib] at step
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply le_trans step
  apply sum_le_sum
  intro X _
  rw [hvx]
  unfold D
  exact le_of_eq (by ring)

theorem equal_on_support (h : Optimal A w) (hi : 0 < w i) :
    ∑ X ∈ A, deficit w X ^ 2 = ∑ X ∈ A, deficit w X * miss X i := by
  let z := ∑ X ∈ A, deficit w X ^ 2
  let g (j : ι) := ∑ X ∈ A, deficit w X * miss X j
  have mean : ∑ j, w j * g j = z := by
    simp only [g,mul_sum]
    rw [sum_comm]
    unfold z
    apply sum_congr rfl
    intro X _
    calc
      _ = ∑ j, deficit w X * (w j * miss X j) := sum_congr rfl fun _ _ => by ring
      _ = deficit w X ^ 2 := by rw [← mul_sum, sq]; rfl
  apply le_antisymm (minimum_omission h i)
  by_contra! ht
  have bad : ∑ j, w j * z < ∑ j, w j * g j :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (minimum_omission h j) (h.nn j))
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left ht hi⟩
  rw [← sum_mul,h.total,one_mul,mean] at bad
  exact (lt_irrefl _ bad)

theorem support_maximal (h : Optimal A w) (sep : Separated A)
    (hi : 0 < w i) : maximal A i := by
  intro j sub
  apply sep.distinct
  apply Subset.antisymm sub
  intro Y hY
  obtain ⟨ha,hj⟩ := mem_filter.mp hY
  apply mem_filter.mpr
  refine ⟨ha,?_⟩
  by_contra hiy
  have dy : 0 < deficit w Y := by
    have p : 0 < w i * miss Y i := by simpa [miss,hiy] using hi
    exact p.trans_le (single_le_sum (f := fun z => w z * miss Y z)
      (fun z _ => mul_nonneg (h.nn z) (by unfold miss; split <;> norm_num)) (mem_univ _))
  have contra : ∑ X ∈ A, deficit w X * miss X j < ∑ X ∈ A, deficit w X * miss X i := by
    apply sum_lt_sum
    · intro X hX
      apply mul_le_mul_of_nonneg_left _ (deficit_nn h X)
      by_cases hii : i ∈ X
      · have hjj := (mem_filter.mp (sub (mem_filter.mpr ⟨hX,hii⟩))).2
        simp [miss,hii,hjj]
      · simp only [miss,ite_eq_right hii]
        split <;> norm_num
    · exact ⟨Y,ha,by simpa [miss,hiy,hj] using dy⟩
  rw [← equal_on_support h hi] at contra
  exact (not_lt_of_ge (minimum_omission h j)) contra

/-- Delete every row meeting all maximal columns and one additional
row per maximal column. No movement of rows is needed. -/
theorem deletion_block (sep : Separated A) (ne : A.Nonempty)
    {M : Finset ι} (hm : ∀ i, i ∈ M ↔ maximal A i) :
    ∃ T ⊆ A, #T = #(A.filter (M ⊆ ·)) + #M ∧
      Fintype.card ι + 1 ≤ #T ∧ ∀ i ∈ M, #(avoid T i) = 1 := by
  choose C ha hi sub using sep.omitter
  have imp {j k : ι} (hj : j ∉ C k) : col A j ⊆ col A k := by
    intro X hx
    obtain ⟨hxa,hxj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxa,not_not.mp (fun hh => hj (sub k X hxa hh hxj))⟩
  have inj : Function.Injective C := by
    intro a b e
    exact sep.distinct (Subset.antisymm (imp (by rw [← e]; exact hi a))
      (imp (by rw [e]; exact hi b)))
  let B := A.filter (M ⊆ ·)
  let T := B ∪ M.image C
  have d : Disjoint B (M.image C) := by
    apply disjoint_left.mpr
    intro X hX hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact hi j ((mem_filter.mp hX).2 hj)
  have big : insert (univ : Finset ι) (univ.image C) ⊆ T := by
    intro X hX
    rcases mem_insert.mp hX with rfl|hx
    · exact mem_union_left _ (mem_filter.mpr ⟨sep.univ_mem ne,subset_univ _⟩)
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    by_cases hj : j ∈ M
    · exact mem_union_right _ (mem_image_of_mem _ hj)
    refine mem_union_left _ (mem_filter.mpr ⟨ha j,?_⟩)
    intro k hk
    by_contra miss
    exact hj (((hm k).mp hk j (imp miss)) ▸ hk)
  have top : (univ : Finset ι) ∉ univ.image C := by
    intro hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hx
    exact hi j (hj.symm ▸ mem_univ j)
  refine ⟨T,union_subset (filter_subset _ _) ?_,?_,?_,?_⟩
  · intro X hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ha _
  · unfold T B
    rw [card_union_of_disjoint d,card_image_of_injective M inj]
  · have size := card_le_card big
    rwa [card_insert_of_notMem top,card_image_of_injective _ inj,card_univ] at size
  · intro j hj
    suffices avoid T j = {C j} by rw [this,card_singleton]
    ext X
    constructor
    · intro hx
      obtain ⟨hh,hxj⟩ := mem_filter.mp hx
      rcases mem_union.mp hh with hb|ht
      · exact (hxj ((mem_filter.mp hb).2 hj)).elim
      obtain ⟨k,_,rfl⟩ := mem_image.mp ht
      exact mem_singleton.mpr (congrArg C ((hm j).mp hj k (imp hxj)).symm)
    · intro hx
      rw [mem_singleton.mp hx]
      exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem C hj),hi _⟩

section Split
variable {α : Type*} {T : Finset α} {r S : α → ℝ}
  {N a E B P V : ℝ}

/-- Decomposing the row weights into retained and deleted fractions. -/
theorem split_mass (hN : ∑ j ∈ T, r j = N)
    (ha : ∑ j ∈ T, r j * S j = N*a)
    (he : ∑ j ∈ T, (1-r j)*(1-S j) = N*E) :
    ∑ j ∈ T, (1-S j) = N*(1-a+E) := by
  calc
    _ = ∑ j ∈ T, ((r j-r j*S j)+(1-r j)*(1-S j)) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,hN,ha,he]; ring

theorem split_moment (hN : ∑ j ∈ T, r j = N)
    (ha : ∑ j ∈ T, r j * S j = N*a)
    (he : ∑ j ∈ T, (1-r j)*(1-S j) = N*E)
    (hb : ∑ j ∈ T, (1-r j)*(1-S j)^2 = N*B)
    (hv : ∑ j ∈ T, r j*(S j-a)^2 = N*V) :
    ∑ j ∈ T, (1-S j)*S j = N*(a-a^2-V+E-B) := by
  calc
    _ = ∑ j ∈ T, ((1-2*a)*(r j*S j)+a^2*r j-r j*(S j-a)^2+
        (1-r j)*(1-S j)-(1-r j)*(1-S j)^2) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hN,ha,hv,he,hb]
      ring

theorem square_identity (pos : 0 < N) (hN : ∑ j ∈ T, r j = N)
    (ha : ∑ j ∈ T, r j * S j = N*a)
    (he : ∑ j ∈ T, (1-r j)*(1-S j) = N*E)
    (hb : ∑ j ∈ T, (1-r j)*(1-S j)^2 = N*B)
    (hv : ∑ j ∈ T, r j*(S j-a)^2 = N*V)
    (hp : ∑ j ∈ T, (1-S j)*S j = (∑ j ∈ T, (1-S j))*P) :
    (a+E-P)*(1-a+E) = V + E^2 + B := by
  rw [split_moment hN ha he hb hv,split_mass hN ha he] at hp
  apply mul_left_cancel₀ pos.ne'
  linarith only [hp]

theorem square_control (ha : a < 1) (he : 0 ≤ E) (hv : 0 ≤ V) (hb : 0 ≤ B)
    (id : (a+E-P)*(1-a+E) = V + E^2 + B) :
    P ≤ a+E ∧ E^2 ≤ (a+E-P)*(1-a+E) ∧ B ≤ (a+E-P)*(1-a+E) := by
  have h : 0 ≤ (a+E-P)*(1-a+E) := by rw [id]; positivity
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left h (by linarith)),?_,?_⟩
  · linarith
  · linarith [sq_nonneg E]

/-- The adversarial choice of deletions for a given comparison point. -/
theorem weighted_threshold (T : Finset α) (S : α → ℝ) {c : ℝ} (hc : c < 1) :
    ∑ j ∈ T, (if (1+c)/2 < S j then 1-S j else S j-c) =
      (∑ j ∈ T, (S j-c)) - (1-c)*∑ j ∈ T, max (1-2*(1-S j)/(1-c)) 0 := by
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have pos : 0 < 1-c := by linarith
  rw [mul_max_of_nonneg _ _ pos.le,mul_zero,mul_sub,mul_one,
    mul_div_cancel₀ _ pos.ne']
  split
  · rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    ring
end Split

lemma three_squares {a b c d : ℝ}
    (ha : |a| ≤ d) (hb : |b| ≤ d) (hc : |c| ≤ d)
    (ab : 0 ≤ a+b) (bc : 0 ≤ b+c) (ac : 0 ≤ a+c) :
    a^2+b^2+c^2 ≤ 3*d*(a+b+c) := by
  have test (v : ℝ) (h : |v| ≤ d) (le : |v| ≤ a+b+c) :
      v^2 ≤ d*(a+b+c) := by
    rw [← sq_abs, sq]
    exact mul_le_mul h le (abs_nonneg v) ((abs_nonneg _).trans h)
  have A := test _ ha (abs_le.mpr ⟨by linarith,by linarith⟩)
  have B := test _ hb (abs_le.mpr ⟨by linarith,by linarith⟩)
  have C := test _ hc (abs_le.mpr ⟨by linarith,by linarith⟩)
  linarith only [A,B,C]

def tripleTest (p v : ℝ) := (v-p)*(1+3*((3*p-1)/2)-v)

/-- On complete coverage each pair leaves weight at most p uncovered,
and the two residuals avoiding any given row sum to at most 1-p. -/
theorem complete_triple {a b c p : ℝ}
    (ha : 1-a ≤ p) (hb : 1-b ≤ p) (hc : 1-c ≤ p)
    (ta : a ≤ 2*p) (tb : b ≤ 2*p) (tc : c ≤ 2*p)
    (ab : (1-a)+(1-b) ≤ 1-p) (bc : (1-b)+(1-c) ≤ 1-p)
    (ac : (1-a)+(1-c) ≤ 1-p) :
    3*((1-p)/2)*(4*p-1) ≤ tripleTest p a + tripleTest p b + tripleTest p c := by
  let y := (1+p)/2
  let d := (3*p-1)/2
  have t := three_squares (d := d) (a := a-y) (b := b-y) (c := c-y)
    (abs_le.mpr ⟨by unfold y d; linarith, by unfold y d; linarith⟩)
    (abs_le.mpr ⟨by unfold y d; linarith, by unfold y d; linarith⟩)
    (abs_le.mpr ⟨by unfold y d; linarith, by unfold y d; linarith⟩)
    (by unfold y; linarith) (by unfold y; linarith) (by unfold y; linarith)
  unfold tripleTest y d at *
  linarith only [t]

/-- The expectation of the quadratic uses equality of the pair variance. -/
theorem triple_mean {α : Type*} (T : Finset α) (w v : α → ℝ) (p u : ℝ)
    (hw : ∑ i ∈ T, w i = 1)
    (h : ∑ i ∈ T, w i * v i = 1-(1-p)^2)
    (var : ∑ i ∈ T, w i * (v i-(1-(1-p)^2))^2 = u^2) :
    ∑ i ∈ T, w i * tripleTest p (v i) =
      p*(1-p)*((1-p)^2+3*((3*p-1)/2))-u^2 := by
  let z := 1-(1-p)^2
  let m := 1+p+3*((3*p-1)/2)-2*z
  calc
    _ = ∑ i ∈ T, (w i * tripleTest p z + (w i * v i)*m -
        w i*(z*m) - w i * (v i-z)^2) := by
      apply sum_congr rfl
      intro i _
      unfold m tripleTest
      ring
    _ = _ := by
      simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,hw,h,z,var]
      unfold tripleTest m z
      ring

/-- Compensate the deficit at orders higher than two by their mean charge.
Here A is the pair lower bound and g the mean lower bound over the orders. -/
theorem order_slope {A g c x R lam v z : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hv : 0 ≤ v)
    (hz : z ≤ x/c) (slope : v = c*A/x-R*lam)
    (line : A-z*v ≤ g) : x*lam*R ≤ c*g := by
  have e : x*v = c*A-x*R*lam := by rw [slope,mul_sub,mul_div_cancel₀ _ hx.ne',mul_assoc x R lam]
  have p := mul_le_mul_of_nonneg_right ((le_div_iff₀ hc).mp hz) hv
  linarith only [e,p,mul_le_mul_of_nonneg_left line hc.le]

/-- A signed lower enclosure e for A-xF is enough. -/
theorem interval_line {A c x R lam F e n a eta z t : ℝ}
    (defA : A = x*F+e) (hx : 0 < x)
    (hn : 0 ≤ n) (hF : 0 ≤ F) (h : a ≤ c)
    (ht : t ≤ F) (coeff : x ≤ n*a)
    (err : eta ≤ c*e/x)
    (test : 0 ≤ (n*a-x)*t+n*(eta-R*lam)-e+z) :
    A-n*(c*A/x-R*lam) ≤ z := by
  have p : (n*a-x)*t ≤ (n*c-x)*F := by
    apply le_trans (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr coeff))
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_left h hn) le_rfl) hF
  have u : c*A/x = c*F+c*e/x := by
    rw [defA,mul_add,add_div]
    have := hx.ne'
    field_simp
  rw [u,defA]
  linarith only [test,p,mul_le_mul_of_nonneg_left err hn]

theorem rms_threshold {a R y Z V : ℝ}
    (ha : y ≤ a) (hr : y ≤ R)
    (test : V ≤ 4*(a-y)*(R-y))
    (rad : Z^2 ≤ (a-R)^2+V) : y ≤ (a+R-Z)/2 := by
  by_contra! bad
  have h : 0 < (Z-(a+R-2*y))*(Z+(a+R-2*y)) :=
    mul_pos (by linarith) (by linarith)
  linarith only [test,rad,h]

/-- The exact-tangent test near the upper endpoint c=1/2. -/
theorem tangent_error {d u t g Z : ℝ} (hd : 0 < d)
    (hu : 0 ≤ u) (hg : 0 ≤ g)
    (test : t^2*u ≤ 8*g*d)
    (rad : Z^2 ≤ d^2+t^2*u^2) : 0 ≤ 2*g*u+(d-Z)/2 := by
  have pos := mul_nonneg hg hu
  have h := rms_threshold (a := 0) (R := d) (y := -(2*g*u)) (Z := Z)
    (V := t^2*u^2) (by linarith) (by linarith)
    (by linarith only [mul_le_mul_of_nonneg_right test hu,sq_nonneg (g*u)])
    (by linarith)
  linarith only [h]

theorem pair_clip {p v R : ℝ} (hp : 0 < p)
    (lo : p ≤ v) (hi : v ≤ 2*p) (hr : 0 ≤ R) :
    min 2 (R/p^2)*(v-p)^2 ≤ min (2*(v-p)^2) R := by
  apply le_min (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))
  have h : (v-p)^2 ≤ p^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ v by linarith)]
  calc
    _ ≤ R/p^2*(v-p)^2 := mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)
    _ ≤ R/p^2*p^2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = R := div_mul_cancel₀ R (by positivity)

theorem full_improvement (c : ℝ) :
    796/100000 < (518/1000+27/100*(c-2/5)+7*(c-2/5)^2)-(4/5*c+9/50) := by
  linarith only [sq_nonneg (1400*(c-2/5)-53)]

theorem polynomial_mono {a b : ℝ} (ha : 38196/100000 ≤ a) (hab : a ≤ b) :
    518/1000+27/100*(a-2/5)+7*(a-2/5)^2 ≤
    518/1000+27/100*(b-2/5)+7*(b-2/5)^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ 27/100+7*(a+b-4/5) by linarith)
  linarith only [h]

end Frankl.Intrinsic
