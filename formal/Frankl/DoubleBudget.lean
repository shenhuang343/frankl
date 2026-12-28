module
public import Frankl.FibreBudget
public import Frankl.SingletonLift

/-!
# Good groups and two kinds of groups without the empty trace

The rank-boundary test is a hypothesis as in FibreBudget. Units of the
exception budget have cost two. A group without even a singleton pays
for two units.
-/
@[expose] public section
namespace Frankl.DoubleBudget
open Finset LocalWeights StoppedFibre RankBoundary

variable {α : Type*} [DecidableEq α] {P H : Finset (Finset α)}
    {V : Finset α} {x : α}

lemma singleton_sum (st : Stable P H) (s : {x} ∈ H) : #P ≤ 2*#H := by
  have inc : P.image (insert x) ⊆ H := by
    intro A h
    obtain ⟨B,b,rfl⟩ := mem_image.mp h
    simpa using st.2 _ s _ b
  have p : P ⊆ H ∪ H.image (fun Y => Y.erase x) := by
    intro A a
    have y := inc (mem_image.mpr ⟨A,a,rfl⟩)
    by_cases e : x ∈ A
    · exact mem_union_left _ (insert_eq_of_mem e ▸ y)
    exact mem_union_right _ (mem_image.mpr ⟨insert x A,y,erase_insert e⟩)
  have := (card_le_card p).trans (card_union_le ..)
  have := card_image_le (s:=H) (f:=fun Y => Y.erase x)
  omega

lemma no_small (v : 4 ≤ #V) (top : V ∈ H) (no : ∀ A ∈ H, 2 ≤ #A) :
    (4 : ℤ) ≤ ∑ X ∈ H, (#(forced H X) : ℤ) := by
  obtain ⟨A,a,_,e⟩ := small_row top
  let f := fun X => (#(forced H X) : ℤ)
  have ok (X) : 0 ≤ f X := Int.natCast_nonneg _
  have p : 2 ≤ f A := by unfold f; rw [e]; exact_mod_cast no _ a
  by_cases large : 4 ≤ #A
  · exact le_trans (show 4 ≤ f A by unfold f; rw [e]; exact_mod_cast large)
      (single_le_sum (fun X _ => ok X) a)
  have av : V ≠ A := by intro h; rw [h] at v; omega
  have ex : ∃ B ∈ H.erase A, 2 ≤ f B := by
    by_cases h : ∀ Y ∈ H, A ⊆ Y
    · have sub : A ⊆ forced H V :=
        fun _ z => mem_filter.mpr ⟨h _ top z,fun _ hy _ => h _ hy z⟩
      refine ⟨V,mem_erase.mpr ⟨av,top⟩,?_⟩
      unfold f
      exact_mod_cast (no _ a).trans (card_le_card sub)
    push Not at h
    obtain ⟨Y,y,u⟩ := h
    obtain ⟨B,b,by',e'⟩ := small_row y
    refine ⟨B,mem_erase.mpr ⟨fun eq => u (eq ▸ by'),b⟩,?_⟩
    unfold f
    rw [e']
    exact_mod_cast no _ b
  obtain ⟨B,b,hb⟩ := ex
  have h := single_le_sum (f := f) (fun X _ => ok X) b
  change 4 ≤ ∑ X ∈ H, f X
  rw [← sum_erase_add H f a]
  omega

lemma two_units (test : BoundaryTest P V) (hv : H ⊆ V.powerset) (st : Stable P H)
    (v : 4 ≤ #V) (top : V ∈ H) (no : ∀ A ∈ H, 2 ≤ #A) :
    4 ≤ ∑ X ∈ H, bill V X := (no_small v top no).trans (test H hv st)

lemma compulsory (test : BoundaryTest P V) (hv : H ⊆ V.powerset) (st : Stable P H)
    (h : ∀ A ∈ H, x ∈ A) : (#H : ℤ) ≤ ∑ X ∈ H, bill V X := by
  apply le_trans _ (test H hv st)
  calc
    _ = ∑ _X ∈ H, (1:ℤ) := by simp
    _ ≤ _ := by
      exact sum_le_sum fun A a => by
        have t : x ∈ forced H A := mem_filter.mpr ⟨h A a,fun Y y _ => h Y y⟩
        exact_mod_cast card_pos.mpr ⟨x,t⟩

lemma point_fibre (st : Stable P H) (x : α) :
    Stable P {A ∈ H | x ∈ A} := by
  constructor
  · intro A a B b
    exact mem_filter.mpr ⟨st.1 _ (mem_filter.mp a).1 _ (mem_filter.mp b).1,
      mem_union_left _ (mem_filter.mp a).2⟩
  intro A a B b
  exact mem_filter.mpr ⟨st.2 _ (mem_filter.mp a).1 _ b,mem_union_left _ (mem_filter.mp a).2⟩

theorem point_cost (test : BoundaryTest P V) (pv : P ⊆ V.powerset) (joined : Joined P)
    (x : α) : (#{A ∈ P | x ∈ A} : ℤ) ≤ ∑ A ∈ P with x ∈ A, bill V A :=
  compulsory (x:=x) test ((filter_subset _ _).trans pv)
    (point_fibre ⟨joined,joined⟩ x) (fun _ h => (mem_filter.mp h).2)

theorem unit_choice (test : BoundaryTest P V) (hv : H ⊆ V.powerset)
    (st : Stable P H) (v : 4 ≤ #V) (top : V ∈ H) (no : ∅ ∉ H) :
    (2 ≤ ∑ X ∈ H, bill V X) ∧ (#P ≤ 2*#H ∨ 4 ≤ ∑ X ∈ H, bill V X) := by
  refine ⟨(missing_empty (by omega) top no).trans (test H hv st),?_⟩
  by_cases h : ∃ x, {x} ∈ H
  · obtain ⟨x,a⟩ := h
    exact Or.inl (singleton_sum st a)
  refine Or.inr (two_units test hv st v top ?_)
  intro A a
  have p := card_pos.mpr (ne_empty_iff_nonempty.mp (show A ≠ ∅ by rintro rfl; exact no a))
  by_contra! n
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show #A = 1 by omega)
  exact h ⟨x,a⟩


section Ledger
variable {w N C c a v m h b : ℤ}

theorem unit_discount (cost : 0 ≤ c) (price : 2 ≤ w) (ne : 2 ≤ N)
    (main : a = w*N+c) (low : v = w*(N/2)+1) :
    v ≤ a ∧ 2*v-a ≤ 2 := by
  have p := mul_le_mul_of_nonneg_left (show 2*(N/2) ≤ N by omega)
    (show 0 ≤ w by omega)
  have u := mul_le_mul_of_nonneg_left (show 1 ≤ N/2 by omega)
    (show 0 ≤ w by omega)
  constructor <;> linarith

theorem bad_charge {K j : ℤ} (price : 2 ≤ w) (low : v = w*(N/2)+1)
    (gap : 2*v-a ≤ 2) (size : 0 ≤ K) (bill : 2 ≤ j) (choice : N ≤ 2*K ∨ 4 ≤ j) :
    ∃ d : ℤ, 1 ≤ d ∧ 2*d ≤ j ∧ a-(a-v)*d ≤ w*K+j := by
  rcases choice with one|two
  · refine ⟨1,by omega,by omega,?_⟩
    have p := mul_le_mul_of_nonneg_left (show N/2 ≤ K by omega)
      (show 0 ≤ w by omega)
    linarith
  refine ⟨2,by omega,by omega,?_⟩
  linarith [mul_nonneg (show 0 ≤ w by omega) size]

variable {ι : Type*} {T : Finset ι} {R L d : ι → ℤ}

theorem charge_count {z : ι} [DecidableEq ι] (hz : z ∈ T) (bill : (∑ i ∈ T, R i) ≤ C)
    (exp : ∀ i ∈ T, 2*d i ≤ R i) (root : c ≤ R z) (zero : d z = 0)
    (rounding : C-c < 2*(b+1)) : (∑ i ∈ T, d i) ≤ b := by
  have t := sum_le_sum (s:=T.erase z) (f:=fun i => 2*d i) (g:=R)
    fun i hi => exp _ (mem_erase.mp hi).2
  rw [← mul_sum] at t
  rw [← sum_erase_add T R hz] at bill
  rw [← sum_erase_add T d hz]
  omega

theorem ledger (count : (∑ i ∈ T, d i) ≤ b) (gap : v ≤ a)
    (bill : (∑ i ∈ T, R i) ≤ C) (size : (∑ i ∈ T, L i) = m-h)
    (bounds : ∀ i ∈ T, a-(a-v)*d i ≤ w*L i + R i) :
    a*#T ≤ w*(m-h)+C+(a-v)*b := by
  have p := sum_le_sum bounds
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,← mul_sum,size] at p
  linarith [mul_le_mul_of_nonneg_left count (sub_nonneg.mpr gap)]

theorem forced_count {f D : ℤ} {bad : ι → Prop} [DecidablePred bad]
    (value : 1 ≤ f) (degree : (∑ i ∈ T, R i) ≤ D)
    (exception : (#{i ∈ T | bad i} : ℤ) ≤ b)
    (occ : ∀ i ∈ T, (if bad i then 1 else f) ≤ R i) :
    (#T : ℤ) + (f-1)*max 0 ((#T : ℤ)-b) ≤ D := by
  have side : (∑ i ∈ T, (f - (if bad i then f-1 else 0))) ≤ ∑ i ∈ T, R i := by
    refine sum_le_sum fun i hi => ?_
    have := occ i hi
    split_ifs at * <;> omega
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at side
  have p : (#{i ∈ T | bad i} : ℤ) ≤ #T := by exact_mod_cast card_filter_le T bad
  have z : max 0 ((#T : ℤ)-b) ≤ #T - (#{i ∈ T | bad i} : ℤ) := by omega
  linarith [mul_le_mul_of_nonneg_left z (sub_nonneg.mpr value)]

theorem row_interval {t l k r u q p : ℤ}
    (first : m+1 ≤ 2*l*t) (second : m+5-2*r ≤ 2*k*t)
    (rank : 8*m+u ≤ p+q*N-8*c)
    (budget : a*t ≤ w*(m-h)+C+(a-v)*b) :
    m ≤ min ((p+q*N-8*c-u)/8) (min (2*t*l-1) (2*t*k+2*r-5)) ∧
    a*t - (C-w*h+(a-v)*b) ≤ w*m := by
  constructor
  · rw [le_min_iff,le_min_iff]
    refine ⟨by omega,by linarith,by linarith⟩
  linarith

end Ledger
end Frankl.DoubleBudget
