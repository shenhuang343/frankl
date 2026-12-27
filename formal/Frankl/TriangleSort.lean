module

public import Frankl.TriangleOrder

/-!
# Sorting a triple without losing repeated indices
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle.Price

variable {I : Type*} (P : Price) {d : I → I → ℝ} {y : ℝ}

def Tested (d : I → I → ℝ) (y : ℝ) : Prop :=
  ∀ i j k, d k i ≤ d j k → d j k ≤ d i j → P.C < d i j →
    ∃ x, 0 ≤ x ∧ x ≤ y ∧ P.check x (d i j) (d j k) (d k i) ≤ 0

lemma sorted_test (hy : 0 ≤ y) (hd : ∀ i j, 0 ≤ d i j)
    (hl : ∀ i j, d i j < 2*P.m)
    (ht : ∀ i j k, d i j ≤ d j k+d k i)
    (tested : P.Tested d y) (i j k : I) (h1 : d k i ≤ d j k) (h2 : d j k ≤ d i j) :
    P.total y (d i j) (d j k) (d k i) ≤ 0 := by
  rcases le_or_gt (d i j) P.C with h|h
  · exact P.below hy (hd k i) h1 h2 (hl i j) (ht i j k) h
  obtain ⟨x,hx,hxy,H⟩ := tested i j k h1 h2 h
  exact (P.bound_sorted (hd k i) h1 h2 (hl i j) (ht i j k) hx hxy).trans H

lemma all_orders (hy : 0 ≤ y) (hd : ∀ i j, 0 ≤ d i j)
    (hl : ∀ i j, d i j < 2*P.m) (hs : ∀ i j, d i j = d j i)
    (ht : ∀ i j k, d i j ≤ d j k+d k i)
    (tested : P.Tested d y) (i j k : I) :
    P.total y (d i j) (d j k) (d k i) ≤ 0 := by
  have ordered := P.sorted_test hy hd hl ht tested
  have longest (a b c : I) (h1 : d b c ≤ d a b) (h2 : d c a ≤ d a b) :
      P.total y (d a b) (d b c) (d c a) ≤ 0 := by
    rcases le_total (d c a) (d b c) with h|h
    · exact ordered a b c h h1
    rw [P.reverse,hs a b,hs c a,hs b c]
    exact ordered b a c (by rwa [hs c b,hs a c]) (by rwa [hs a c,hs b a])
  rcases le_total (d j k) (d i j) with h|h
  · rcases le_total (d k i) (d i j) with h'|h'
    · exact longest i j k h h'
    rw [P.rotate,P.rotate]
    exact longest k i j h' (h.trans h')
  rw [P.rotate]
  rcases le_total (d k i) (d j k) with h'|h'
  · exact longest j k i h' h
  rw [P.rotate]
  exact longest k i j (h.trans h') h'

end Frankl.Triangle.Price
