module

public import Frankl.GroupProducts

/-!
# Tests of equal size and their total marked balances
-/

@[expose] public section
namespace Frankl.RepeatedBlocks
open Finset LocalWeights StopEvents Classes SingleFace Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {β ι : Type*} {I : Finset ι} {v : ι → Finset α}
  {b : ι → CubeFamily α} {h : ι → β → CubeFamily α} {R : β → CubeFamily α}

noncomputable def relative (j : α) (H : CubeFamily α) := mark j H / (#H:ℝ)

lemma Products.total [Fintype β] (g : Products I v b h B R)
    (p : ∀ i ∈ I, ListOn (v i) (b i) (h i)) {i : ι} (u : i ∈ I) (e : j ∈ v i)
    {K : ℕ} (z : ∀ w, #(R w) = K) :
    ∑ w, mark j (R w) = K * ∑ w, relative j (h i w) := by
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [relative,← mul_div_assoc]
  have y : 0 < (#(h i w):ℝ) := by exact_mod_cast (p _ u).positive w
  rw [eq_div_iff y.ne',g.testMark w i u j e,z w]

lemma base_strict (x : ∅ ∈ B) (j : α) : mark j B < (#B:ℝ) := by
  have l := card_lt_card (show B.filter (j ∈ ·) ⊂ B from
    ⟨filter_subset ..,fun h => notMem_empty j (mem_filter.mp (h x)).2⟩)
  rw [mark_eq]
  linarith only [show (#(B.filter (j ∈ ·)):ℝ) < #B by exact_mod_cast l]

theorem equal_size [Fintype β] (g : Products I v b h B R)
    (p : ∀ i ∈ I, ListOn (v i) (b i) (h i))
    {K : ℕ} (z : ∀ w, (∏ i ∈ I, #(h i w)) = K)
    (l : ∀ i ∈ I, ∀ j ∈ v i, (K:ℝ)*(∑ w, relative j (h i w)) ≤ -(#B:ℝ)) :
    Wins (I.biUnion v) B R := by
  intro j hj
  obtain ⟨i,u,e⟩ := mem_biUnion.mp hj
  rw [g.total p u e (fun w => (g.sizes w).trans (z w))]
  have t := l i u j e
  have a := base_strict g.listed.empty j
  exact ⟨t.trans (neg_nonpos.mpr (Nat.cast_nonneg _)),by linarith only [a,t]⟩


lemma total_nonpos [Fintype β] (g : Products I v b h B R)
    (p : ∀ i ∈ I, ListOn (v i) (b i) (h i))
    {K : ℕ} (z : ∀ w, (∏ i ∈ I, #(h i w)) = K)
    (l : ∀ i ∈ I, ∀ j ∈ v i, (∑ w, relative j (h i w)) ≤ -1) [Nonempty β] :
    Wins (I.biUnion v) B R := by
  have a : #B ≤ K := by
    obtain ⟨w⟩ := (inferInstance : Nonempty β)
    rw [← z w,← g.sizes w]
    exact card_le_card (g.listed.sub w)
  refine equal_size g p z fun i u j e => ?_
  have y := mul_le_mul_of_nonneg_left (l i u j e) (Nat.cast_nonneg K)
  linarith only [y,show (#B:ℝ) ≤ K by exact_mod_cast a]

theorem two_sizes [Fintype β] (g : Products I v b h B R)
    (p : ∀ i ∈ I, ListOn (v i) (b i) (h i)) {K : ℕ}
    (z : ∀ w, (∏ i ∈ I, #(h i w)) = K)
    {D : β → CubeFamily α} {f : ι → β → CubeFamily α}
    (g' : Products I v b f B D) (p' : ∀ i ∈ I, ListOn (v i) (b i) (f i))
    {N : ℕ} (z' : ∀ w, (∏ i ∈ I, #(f i w)) = N)
    (l : ∀ i ∈ I, ∀ j ∈ v i, (K:ℝ)*(∑ w, relative j (h i w)) +
      (N:ℝ)*(∑ w, relative j (f i w)) ≤ -(#B:ℝ)) :
    Wins (I.biUnion v) B (fun u : β ⊕ β => Sum.elim R D u) := by
  intro j hj
  obtain ⟨i,u,e⟩ := mem_biUnion.mp hj
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [g.total p u e (fun w => (g.sizes w).trans (z w)),
    g'.total p' u e (fun w => (g'.sizes w).trans (z' w))]
  have t := l i u j e
  exact ⟨t.trans (neg_nonpos.mpr (Nat.cast_nonneg _)),
    by linarith only [base_strict g.listed.empty j,t]⟩

end Frankl.RepeatedBlocks
