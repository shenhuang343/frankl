module

public import Frankl.TripleWeights

/-!
# Losses after truncation and changes of target price
-/

@[expose] public section
namespace Frankl.TripleFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {h s t d q y z a b : ℝ} {g f r : α → ℝ}

structure Prices (V : Finset α) (g f : α → ℝ) (h q : ℝ) : Prop where
  self : q ≤ min h cap
  base : ∀ j ∈ V, limit ≤ f j
  charge : ∀ j ∈ V, 0 ≤ extra h (g j) (f j)
  rate : ∀ j ∈ V, q-2*(h-g j)/3 ≤ min cap (f j)
  pair : ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
    gap h q ≤ extra h (g i) (f i)+extra h (g j) (f j)

noncomputable def bill (V : Finset α) (g f : α → ℝ) :=
  ∑ j ∈ V, (offset+min cap (f j))*g j

omit [DecidableEq α] in
lemma price_floor (p : Prices V g f h q) (x : i ∈ V) :
    limit ≤ min cap (f i) :=
  le_min (by unfold limit cap;norm_num) (p.base i x)

omit [DecidableEq α] in
lemma bill_floor (p : Prices V g f h q) (pos : ∀ j ∈ V, 0 ≤ g j) :
    (offset+limit)*(∑ j ∈ V, g j) ≤ bill V g f := by
  rw [mul_sum]
  exact sum_le_sum fun _ x => mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (price_floor p x)) (pos _ x)

omit [DecidableEq α] in
lemma bill_top (p : Prices V g f h q) (pos : ∀ j ∈ V, 0 ≤ g j)
    (x : i ∈ V) {a : ℝ} (m : a ≤ min cap (f i)) :
    (offset+limit)*(∑ j ∈ V, g j)+(a-limit)*g i ≤ bill V g f := by
  have w := SharpFC.add_one (a:=offset+limit) (b:=0) (c:=a-limit)
    (q:=fun j => offset+min cap (f j)) x pos
    (fun j v => by linarith only [price_floor p v]) (by linarith only [m])
  simpa [bill] using w

omit [DecidableEq α] in
lemma bill_fail (p : Prices V g f h q) (pos : ∀ j ∈ V, 0 ≤ g j)
    (u : h ≤ 1) (z : bill V g f < (offset+q)*(1-h))
    (s₀ : (∑ j ∈ V, g j) = s) :
    baseline h s (min h cap) < 0 ∧ s ≤ 2*(1-h) := by
  have e := bill_floor p pos
  rw [s₀] at e
  have n := sub_nonneg.mpr u
  refine ⟨?_,?_⟩
  · unfold baseline
    linarith only [z,e,mul_le_mul_of_nonneg_right p.self n]
  have m := mul_le_mul_of_nonneg_right (p.self.trans (min_le_right ..)) n
  unfold cap at m
  unfold limit offset at e
  unfold offset at z
  linarith only [e,z,m,n]

omit [DecidableEq α] in
lemma top_fail (p : Prices V g f h q) (pos : ∀ j ∈ V, 0 ≤ g j)
    (z : bill V g f < (offset+q)*(1-h)) (iV : i ∈ V)
    (u : g i ≤ 1-h) (s₀ : (∑ j ∈ V, g j) = s) :
    special h s (g i) (min h cap) < 0 := by
  have e := bill_top p pos iV (p.rate i iV)
  rw [s₀] at e
  unfold special baseline
  linarith only [e,z,mul_nonneg (sub_nonneg.mpr p.self) (sub_nonneg.mpr u)]


end Frankl.TripleFC
