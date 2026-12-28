module

public import Frankl.IntegerCopies

/-!
# Integer counts of negative tests in the marked cube
-/

@[expose] public section
namespace Frankl.SmallExtension
open Finset LocalWeights StopEvents Classes SingleFace Restricted Matrix

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {d : ℝ} {T : α → CubeFamily α}

noncomputable def losses (V : Finset α) (T : α → CubeFamily α) :
    Matrix ↥V ↥V ℝ := Matrix.of fun i j => -mark j.val (T i.val)

lemma losses_strict (u : q ∈ simplex V) (e : 0 < d)
    (t : ∀ i ∈ V, Simple V P i (T i)) (z : ∀ i ∈ V, score V q (T i) ≤ -d) :
    StrictRows (losses V T) := by
  refine ⟨fun i j a => neg_nonpos.mpr ((t i.val i.property).others j.property
    (fun b => a (Subtype.ext b.symm))), (fun i => q i.val), fun i => ?_,fun i => ?_⟩
  · by_contra! b
    have k : 0 ≤ score V q (T i.val) := by
      refine sum_nonneg fun j hj => ?_
      by_cases g : j = i.val
      · subst j
        rw [le_antisymm b (u.1.1 _ : 0 ≤ q i.val), zero_mul]
      exact mul_nonneg (u.1.1 _) ((t i.val i.property).others hj g)
    exact (neg_neg_of_pos e).not_ge (k.trans (z i.val i.property))
  change 0 < ∑ j : ↥V, -mark j.val (T i.val) * q j.val
  rw [sum_coe_sort V (fun j => -mark j (T i.val)*q j)]
  simp only [mul_neg,sum_neg_distrib,neg_pos,mul_comm _ (q _)]
  exact (z i.val i.property).trans_lt (neg_neg_of_pos e)

noncomputable def demands (V : Finset α) (A : CubeFamily α) (i : ↥V) :=
  |mark i.val A|

lemma demand_parity (V : Finset α) (A : CubeFamily α) : ParityRow (demands V A) := by
  refine ⟨-(#A:ℤ),fun i => ?_⟩
  rcases le_total 0 (mark i.val A) with u|u
  · refine ⟨(#(A.filter (i.val ∈ ·)):ℤ),?_⟩
    rw [demands,abs_of_nonneg u,mark_eq]
    push_cast
    ring
  refine ⟨(#A:ℤ) - #(A.filter (i.val ∈ ·)),?_⟩
  rw [demands,abs_of_nonpos u,mark_eq]
  push_cast
  ring

lemma loss_parity (V : Finset α) (T : α → CubeFamily α) (i : ↥V) :
    ParityRow (losses V T i) := by
  refine ⟨(#(T i.val):ℤ),fun j => ⟨-(#((T i.val).filter (j.val ∈ ·)):ℤ),?_⟩⟩
  rw [losses,of_apply,mark_eq]
  push_cast
  ring

lemma loss_bound (v : V.Nonempty) (t : ∀ i ∈ V, Simple V P i (T i)) (i : ↥V) :
    losses V T i ⬝ᵥ losses V T i ≤ ((2:ℝ)^(#V-1))^2 := by
  simp only [dotProduct,losses,of_apply,neg_sq,← pow_two]
  rw [sum_coe_sort V (fun j => (mark j (T i.val))^2)]
  exact balance_square (t _ i.property).fit v

lemma demand_bound (v : V.Nonempty) (a : A ⊆ V.powerset) :
    demands V A ⬝ᵥ demands V A ≤ ((2:ℝ)^(#V-1))^2 := by
  simp only [dotProduct,demands,← pow_two,sq_abs]
  rw [sum_coe_sort V (fun j => (mark j A)^2)]
  exact balance_square a v

lemma mark_erase (h : ∅ ∈ A) (i : α) : mark i (A.erase ∅) = mark i A + 1 := by
  have g := add_sum_erase A (fun X => if i ∈ X then (1:ℝ) else -1) h
  rw [ite_eq_right (notMem_empty _)] at g
  unfold mark
  linarith only [g]

lemma start_empty (V : Finset α) (P : CubeFamily α) : ∅ ∈ start V P := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun H h => ?_⟩
  obtain ⟨_,_,t⟩ := mem_tests.mp h
  exact t.full (mem_powerset.mpr (empty_subset _))

lemma solve_tests (v : V.Nonempty) (s : StrictRows (losses V T))
    (t : ∀ i ∈ V, Simple V P i (T i)) (a : A ⊆ V.powerset) :
    ∃ c : α → ℕ, (∀ i ∈ V, c i ≤ 2^((#V-1)^2)) ∧
      ∀ j ∈ V, mark j A + ∑ i ∈ V, (c i:ℝ)*mark j (T i) ≤ 0 := by
  let y := demands V A
  obtain ⟨i,h⟩ := v
  obtain ⟨w,g,r⟩ := bounded_copies ⟨i,h⟩ s (loss_parity V T)
    (fun j => abs_nonneg _) (demand_parity V A)
    (fun j => by rw [Fintype.card_coe];exact loss_bound ⟨i,h⟩ t j)
    (by rw [Fintype.card_coe];exact demand_bound ⟨i,h⟩ a)
  let c (i : α) := if u : i ∈ V then w ⟨i,u⟩ else 0
  have l (i : ↥V) : c i.val = w i := by simp [c]
  refine ⟨c,fun i hi => ?_,fun j hj => ?_⟩
  · simpa only [← l, Fintype.card_coe] using g ⟨i,hi⟩
  have f := r ⟨j,hj⟩
  simp only [← l,losses,of_apply,mul_neg,sum_neg_distrib] at f
  rw [sum_coe_sort V (fun i => (c i:ℝ)*mark j (T i))] at f
  have g : mark j A ≤ y ⟨j,hj⟩ := le_abs_self _
  linarith only [g.trans f]

theorem negative_counts (p : P ⊆ V.powerset) (v : V.Nonempty) (f : ¬Certificate V P) :
    ∃ (T : α → CubeFamily α) (c : α → ℕ), (∀ i ∈ V, Simple V P i (T i)) ∧
      (∀ i ∈ V, c i ≤ 2^((#V-1)^2)) ∧
      ∀ j ∈ V, mark j (start V P) + ∑ i ∈ V, (c i:ℝ)*mark j (T i) < 0 := by
  obtain ⟨q,u,d,e,h⟩ := alternative p v f
  choose! T t z using h
  obtain ⟨c,b,r⟩ := solve_tests v (losses_strict u e t z) t
    ((erase_subset ∅ _).trans (start_fit V P))
  refine ⟨T,c,t,b,fun j hj => ?_⟩
  have g := r _ hj
  rw [mark_erase (start_empty _ _)] at g
  linarith only [g]

end Frankl.SmallExtension
