module

public import Frankl.TraceAffine
public import Mathlib.Data.ZMod.Basic

/-!
# Rank polynomials and parity on a transversal
-/
@[expose] public section
namespace Frankl.TracePolynomial
open Finset LocalWeights Transversal

variable {α R : Type*} [DecidableEq α] [CommRing R] {d t : ℕ}
  {P : Finset (Finset α)} {V T Y : Finset α} {f g : Finset α → R}

lemma Degree.product {β : Type*} (I : Finset β) (F : β → Finset α → R)
    (h : ∀ i ∈ I, Degree 1 (F i)) : Degree #I (fun X => ∏ i ∈ I, F i X) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Degree.const (α := α) (d := 0) (1 : R))
  | @insert i I hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi]
    rw [add_comm]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem avoid_values [DecidableEq R] [Nontrivial R] [NoZeroDivisors R]
    (hp : Joined P) (zero : ∅ ∈ P) (cov : Cover P T) (ht : ∀ Z, Cover P Z → t ≤ #Z)
    (s : P ⊆ V.powerset) (D : Finset R) (nz : 0 ∉ D) :
    2^(t-#D) ≤ #{X ∈ P | (#X : R) ∉ D} := by
  let F := fun (i : R) (X : Finset α) => (#(V ∩ X) : R) + -i
  have low (i) (_ : i ∈ D) : Degree 1 (F i) := (Degree.rank V).add (Degree.const (-i))
  have val : (∏ i ∈ D, F i ∅) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    have : i ≠ 0 := by rintro rfl; exact nz hi
    simp [F,this]
  have cnt := support hp zero cov ht (Degree.product D F low) val
  refine cnt.trans (card_le_card ?_)
  intro X hx
  obtain ⟨px,ok⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨px,fun bad => ?_⟩
  apply (prod_ne_zero_iff.mp ok (#X : R) bad)
  simp [F,inter_eq_right.mpr (mem_powerset.mp (s px))]

theorem even_rows (hp : Joined P) (zero : ∅ ∈ P) (cov : Cover P T)
    (ht : ∀ Z, Cover P Z → t ≤ #Z) (s : P ⊆ V.powerset) :
    2^(t-1) ≤ #{X ∈ P | Even #X} := by
  let _ : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  have h := avoid_values hp zero cov ht s {(1 : ZMod 2)} (by simp)
  rw [card_singleton] at h
  refine h.trans (card_le_card ?_)
  intro X hx
  obtain ⟨px,ok⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨px,ZMod.natCast_eq_zero_iff_even.mp ?_⟩
  have : (#X : ZMod 2) ≠ 1 := fun c => ok (mem_singleton.mpr c)
  generalize (#X : ZMod 2) = x at *
  revert this
  decide +revert

lemma push_sub (P : Finset (Finset α)) (T Y : Finset α) (f g : Finset α → R) :
    push P T (fun X => f X - g X) Y = push P T f Y - push P T g Y := by
  simp [push,mass,mul_sub,sum_sub_distrib]

lemma push_const (h : Least P T) (sy : Y ⊆ T) (c : R) :
    push P T (fun _ => c) Y = c := by
  refine (constant_of_vanish (push P T (fun _ => c)) ?_).trans (push_empty h.1 _)
  exact fun U su ne => vanish h (Degree.const (d := 0) c) (su.trans sy) (card_pos.mpr ne)

lemma push_sum {β : Type*} (P : Finset (Finset α)) (T Y : Finset α)
    (V : Finset β) (F : β → Finset α → R) :
    push P T (fun X => ∑ x ∈ V, F x X) Y = ∑ x ∈ V, push P T (F x) Y := by
  unfold push mass
  simp only [mul_sum]
  rw [sum_comm]

lemma push_indicator (h : Least P T) (sy : Y ⊆ T) (x : α) :
    push P T (fun X => if x ∈ X then (1 : R) else 0) Y = by
      classical
      exact ∑ i ∈ Y, if exchange P T i x then (1 : R) else 0 := by
  classical
  have eq : (fun X => if x ∈ X then (1 : R) else 0) =
      (fun X => 1 - term {x} 1 X) := by
    funext X
    by_cases hx : x ∈ X <;> simp [term,hx]
  rw [eq,push_sub,push_const h sy,missing_linear h sy,sub_sub_cancel]

noncomputable def exchanges (P : Finset (Finset α)) (V T : Finset α) (i : α) : Finset α := by
  classical
  exact V.filter (exchange P T i)

theorem push_rank (h : Least P T) (sy : Y ⊆ T) (V : Finset α) :
    push P T (fun X => (#(V ∩ X) : R)) Y = ∑ i ∈ Y, (#(exchanges P V T i) : R) := by
  classical
  have eq : (fun X => (#(V ∩ X) : R)) =
      fun X => ∑ x ∈ V, if x ∈ X then (1 : R) else 0 := by
    funext X
    simp
  rw [eq,push_sum P T Y V (fun x X => if x ∈ X then (1 : R) else 0)]
  simp_rw [push_indicator h sy]
  rw [sum_comm]
  simp [exchanges,sum_boole]

lemma visible_case (h : Y ∈ visible P T f) :
    ∃ X ∈ P, f X ≠ 0 ∧ X ∩ T = Y := by
  classical
  obtain ⟨X,hx,eq⟩ := mem_image.mp h
  exact ⟨X,(mem_filter.mp hx).1,(mem_filter.mp hx).2,eq⟩

lemma Degree.required (U : Finset α) (c : R) :
    Degree #U (fun X => if U ⊆ X then c else 0) := by
  have h := Degree.product U (fun i (X : Finset α) => if i ∈ X then (1 : R) else 0)
    (fun i _ => Degree.indicator i)
  have m := h.mul (Degree.const (d := 0) c)
  rw [add_zero] at m
  convert m using 1
  funext X
  by_cases inc : U ⊆ X
  · have p : (∏ i ∈ U, if i ∈ X then (1 : R) else 0) = 1 :=
      prod_eq_one fun i hi => by simp [inc hi]
    rw [p]
    simp [inc]
  · obtain ⟨i,hi,out⟩ := not_subset.mp inc
    have p : (∏ i ∈ U, if i ∈ X then (1 : R) else 0) = 0 :=
      prod_eq_zero hi (by simp [out])
    rw [p]
    simp [inc]

theorem polynomial_degree (P : Finset (Finset α)) (T : Finset α) (f : Finset α → R) (d : ℕ) :
    Degree d (polynomial P T f d) := by
  unfold polynomial
  apply Degree.sum _ (fun U X => if U ⊆ X then (-1 : R)^#U * dual (push P T f) U else 0)
  intro U hu
  exact (Degree.required U _).raise (mem_filter.mp hu).2

/-- On each trace one can realize the parity of the sum of the sizes
of the single-exchange sets indexed by that trace. -/
theorem parity_trace (hp : Joined P) (zero : ∅ ∈ P)
    (s : P ⊆ V.powerset) (h : Least P T) (sy : Y ⊆ T) :
    ∃ X ∈ P, X ∩ T = Y ∧ (#X : ZMod 2) = ∑ i ∈ Y, (#(exchanges P V T i) : ZMod 2) := by
  let z := ∑ i ∈ Y, (#(exchanges P V T i) : ZMod 2)
  let q := fun X : Finset α => (1+z) - (#(V ∩ X) : ZMod 2)
  have nz : push P T q Y ≠ 0 := by
    unfold q
    rw [push_sub,push_const h sy,push_rank h sy]
    change 1+z-z ≠ 0
    simp
  obtain ⟨X,px,nz,eq⟩ := visible_case (push_visible hp zero nz)
  refine ⟨X,px,eq,?_⟩
  have ok : ∀ a b : ZMod 2, 1+a-b ≠ 0 → b = a := by decide
  apply ok z
  unfold q at nz
  rwa [inter_eq_right.mpr (mem_powerset.mp (s px))] at nz

end Frankl.TracePolynomial
