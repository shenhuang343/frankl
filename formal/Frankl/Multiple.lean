module

public import Frankl.Grouping

/-!
# Simultaneous charges on marked coordinates

For a fixed direction, a source not leading out of the shadow has a
unique destination. This partitions the rows contributing each charge.
-/

@[expose] public section
noncomputable section
namespace Frankl
open Finset

variable {α : Type*} [DecidableEq α] {A : CubeFamily α} {i : α}

def containing (A : CubeFamily α) (i : α) := A.filter fun Z => i ∈ Z
def escaping (A : CubeFamily α) (i : α) :=
  A.filter fun X => i ∉ X ∧ ∀ Z ∈ A, ¬ insert i X ⊆ Z

theorem charge_partition (h : Closed A) (i : α) (f : Finset α → ℝ) :
    (∑ Z ∈ containing A i, ∑ X ∈ arrows A Z i, f X) +
    (∑ Z ∈ containing A i, f Z) + (∑ X ∈ escaping A i, f X) = ∑ X ∈ A, f X := by
  let U := containing A i
  let V := U.biUnion fun Z => arrows A Z i
  have pair : (↑U : Set (Finset α)).PairwiseDisjoint fun Z => arrows A Z i := by
    intro Z hz W hw ne
    refine disjoint_left.mpr fun X hx hy => ne ?_
    exact gen_unique (mem_filter.mp hz).1 (mem_filter.mp hw).1
      (mem_arrows.mp hx).2.2 (mem_arrows.mp hy).2.2
  have vu : Disjoint V U := by
    refine disjoint_left.mpr fun X hx hu => ?_
    obtain ⟨Z,_,a⟩ := mem_biUnion.mp hx
    exact (mem_arrows.mp a).2.1 (mem_filter.mp hu).2
  have dis : Disjoint (V ∪ U) (escaping A i) := by
    refine disjoint_left.mpr fun X hx hx' => ?_
    obtain ⟨_,missing,out⟩ := mem_filter.mp hx'
    rcases mem_union.mp hx with hb|hu
    · obtain ⟨Z,hz,a⟩ := mem_biUnion.mp hb
      exact out _ (mem_filter.mp hz).1 (mem_gens.mp (mem_arrows.mp a).2.2).1
    · exact missing (mem_filter.mp hu).2
  have allRows : V ∪ U ∪ escaping A i = A := by
    ext X
    constructor
    · intro hx
      rcases mem_union.mp hx with h1|h1
      · rcases mem_union.mp h1 with h2|h2
        · obtain ⟨Z,_,a⟩ := mem_biUnion.mp h2
          exact (mem_arrows.mp a).1
        exact (mem_filter.mp h2).1
      exact (mem_filter.mp h1).1
    intro hx
    by_cases hi : i ∈ X
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hi⟩))
    by_cases inside : ∃ Z ∈ A, insert i X ⊆ Z
    · obtain ⟨Z,hz,a⟩ := h.gen_exists inside
      have iz : i ∈ Z := (mem_gens.mp a).1 (mem_insert_self _ _)
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨Z,mem_filter.mpr ⟨hz,iz⟩,mem_arrows.mpr ⟨hx,hi,a⟩⟩))
    exact mem_union_right _ (mem_filter.mpr
      ⟨hx,hi,fun Z hz s => inside ⟨Z,hz,s⟩⟩)
  rw [← sum_biUnion pair,← sum_union vu,← sum_union dis,allRows]

def charge (A : CubeFamily α) (g : ℕ → ℝ) (X : Finset α) :=
  (#(gens A X):ℝ)*g #(gens A X)

def transferCost (A : CubeFamily α) (T : ℕ → ℝ) (i : α) :=
  ∑ Z ∈ containing A i, ∑ X ∈ arrows A Z i,
    (#(gens A X):ℝ)*(2*(#(extra i X Z):ℝ)*T #(gens A Z))

def spent (A : CubeFamily α) (L : ℕ → ℕ → ℝ) (exit : ℕ → ℝ) (i : α) :=
  (∑ Z ∈ containing A i, ∑ X ∈ arrows A Z i, charge A (L #(gens A Z)) X) +
  ∑ X ∈ escaping A i, charge A exit X

def uplift (A : CubeFamily α) (T : ℕ → ℝ) (d : ℝ) (i : α) :=
  ∑ Z ∈ containing A i, 2*(#(holes A Z i):ℝ)*(d*T #(gens A Z))

variable {L : ℕ → ℕ → ℝ} {T g exit : ℕ → ℝ} {b : ℝ}

structure Marked (L : ℕ → ℕ → ℝ) (T g exit : ℕ → ℝ) (b : ℝ) : Prop where
  out : ∀ j : ℕ, 0 < j → g j ≤ exit j
  cap : ∀ j : ℕ, 0 < j → 2*(j:ℝ)*g j ≤ b
  step : ∀ j : ℕ, 0 < j → T j ≤ 1/(j:ℝ)
  test : ∀ k : ℕ, 0 < k →
    Pays k (corrected k (L k) g b) (T k) ∨ Fits k (corrected k (L k) g b) (T k)

/-- A debit at every row, with the uplift retained. The two local tests
can be used for different destination sizes. -/
theorem Marked.one (m : Marked L T g exit b) (h : Closed A)
    (i : α) {d : ℝ} (hd : 0 ≤ d) (small : d ≤ b/2) :
    transferCost A T i + (∑ X ∈ A, charge A g X) + uplift A T d i ≤
    spent A L exit i + (#(containing A i):ℝ)*b := by
  let U := containing A i
  have value : (∑ Z ∈ U, ((∑ X ∈ arrows A Z i,
        (#(gens A X):ℝ)*(2*(#(extra i X Z):ℝ)*T #(gens A Z))) +
        (∑ X ∈ arrows A Z i, charge A g X) + charge A g Z +
        2*(#(holes A Z i):ℝ)*(d*T #(gens A Z)))) ≤
      ∑ Z ∈ U, ((∑ X ∈ arrows A Z i, charge A (L #(gens A Z)) X) + b) := by
    refine sum_le_sum fun Z hz => ?_
    obtain ⟨mem,hi⟩ := mem_filter.mp hz
    have pos := gen_pos A Z
    have up := raise_rate (j:=(#(gens A Z):ℝ)) (w:=T #(gens A Z))
      (by exact_mod_cast pos) (m.cap _ pos) (m.step _ pos) hd (by simpa using small)
    rw [zero_mul,zero_add] at up
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left up (by positivity))) ?_
    rcases m.test _ pos with c|c
    · exact c.paired h mem hi
    · exact c.paired h mem hi
  have out : ∑ X ∈ escaping A i, charge A g X ≤ ∑ X ∈ escaping A i, charge A exit X := by
    refine sum_le_sum fun X _ => ?_
    exact mul_le_mul_of_nonneg_left (m.out _ (gen_pos A X)) (by positivity)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at value
  rw [← charge_partition h i (charge A g)]
  unfold transferCost spent uplift
  dsimp only [U] at value
  linarith only [value,out]

theorem Marked.many (m : Marked L T g exit b) (h : Closed A)
    (D : Finset α) (d : α → ℝ) (hd : ∀ i ∈ D, 0 ≤ d i)
    (small : ∀ i ∈ D, d i ≤ b/2) :
    (∑ i ∈ D, transferCost A T i) + (#D:ℝ)*(∑ X ∈ A, charge A g X) +
    (∑ i ∈ D, uplift A T (d i) i) ≤
    (∑ i ∈ D, spent A L exit i) + (∑ i ∈ D, (#(containing A i):ℝ)*b) := by
  have p := sum_le_sum (s:=D) (fun i hi => m.one h i (hd _ hi) (small _ hi))
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using p

end Frankl
