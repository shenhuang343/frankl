module

public import Frankl.SignalMean

/-!
# Averaging a cyclic three-column comparison

The entries depend on three independent draws with replacement. The
conditions below are pointwise in all three draws, including ties.
-/

@[expose] public section
noncomputable section
namespace Frankl.Triangle
open SignalMean

variable {I J : Type*} [Fintype I] [Fintype J]

def tri (w : I → ℝ) (f : I → I → I → ℝ) :=
  E w (fun i => E w (fun j => E w (f i j)))

def cyc (f : I → I → I → ℝ) (i j k : I) := f i j k + f j k i + f k i j

lemma commute (p : I → ℝ) (q : J → ℝ) (f : I → J → ℝ) :
    E p (fun i => E q (f i)) = E q (fun j => E p (fun i => f i j)) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

lemma tri_rot (w : I → ℝ) (f : I → I → I → ℝ) :
    tri w (fun i j k => f j k i) = tri w f := by
  unfold tri
  rw [commute]
  congr 1
  funext j
  exact commute w w (fun i k => f j k i)

lemma tri_add (w : I → ℝ) (f g : I → I → I → ℝ) :
    tri w (fun i j k => f i j k + g i j k) = tri w f + tri w g := by
  simp only [tri,SignalMean.add]

lemma tri_cyc (w : I → ℝ) (f : I → I → I → ℝ) : tri w (cyc f) = 3 * tri w f := by
  have b := tri_rot w (fun i j k => f j k i)
  unfold cyc
  rw [tri_add,tri_add,b,tri_rot w f]
  ring

variable {w : I → ℝ}

lemma tri_mono (hw : Law w) {f g : I → I → I → ℝ}
    (h : ∀ i j k, f i j k ≤ g i j k) :
    tri w f ≤ tri w g := mono hw fun i => mono hw fun j => mono hw (h i j)

lemma tri_zero (hw : Law w) (f : I → I → I → ℝ)
    (h : ∀ i j k, cyc f i j k ≤ 0) : tri w f ≤ 0 := by
  have m := tri_mono hw (f := cyc f) (g := fun _ _ _ => 0) h
  rw [tri_cyc] at m
  simp only [tri,SignalMean.const hw] at m ⊢
  linarith only [m]

lemma tri_adjacent (hw : Law w) (d : I → I → ℝ) (symm : ∀ i j, d i j = d j i) :
    2*(pair w d)^2 ≤ tri w (fun i j k => d i j * (d j k + d k i)) := by
  have hs : tri w (fun i j k => d i j * d j k) =
      tri w (fun i j k => d i j * d i k) := by
    unfold tri
    rw [commute]
    simp only [symm]
  have ht : tri w (fun i j k => d i j * d k i) =
      tri w (fun i j k => d i j * d i k) := by
    simp only [symm]
  have b : tri w (fun i j k => d i j * d i k) =
      E w (fun i => (E w (d i))^2) := by
    unfold tri
    simp only [SignalMean.mul,SignalMean.right,pow_two]
  simp only [mul_add,tri_add,hs,ht,b]
  rw [SignalMean.square hw]
  have q : 0 ≤ E w (fun i => (E w (d i)-E w (fun j => E w (d j)))^2) :=
    nonneg hw fun _ => sq_nonneg _
  unfold pair
  linarith only [q]

lemma tri_cross (hw : Law w) {d L a : I → I → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    (h : ∀ i j, L i j ≤ E w (fun k => d j k+d k i)) :
    0 ≤ tri w (fun i j k => a i j*(d j k+d k i-L i j)) := by
  apply nonneg hw
  intro i
  apply nonneg hw
  intro j
  rw [SignalMean.mul,SignalMean.sub,SignalMean.const hw]
  exact mul_nonneg (ha i j) (sub_nonneg.mpr (h i j))

end Frankl.Triangle
