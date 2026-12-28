module

public import Frankl.RepeatEnergy

/-!
# An upper estimate for the quadratic form on expanding systems
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {r d : ℕ} {q : α → ℝ} {c : Finset α → α}

omit [DecidableEq α] in
lemma cauchy (X : Finset α) (q : α → ℝ) :
    (∑ i ∈ X, q i)^2 ≤ #X * squares q X := by
  simpa [squares] using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℝ)) q

omit [DecidableEq α] in
lemma children (X : Finset α) (q : α → ℝ) (x : ℝ) :
    2*x*(∑ j ∈ X, q j) ≤ #X*(2/5*x^2)+5/2*squares q X := by
  have e := sum_le_sum (s:=X) (f:=fun j => 2*x*q j) (g:=fun j => 2/5*x^2+5/2*q j^2)
    fun j _ => by linarith only [sq_nonneg (2*x-5*q j)]
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at e
  exact e

lemma edge_bound (x : i ∈ X) (k : #X = r+1) (q : α → ℝ) :
    cross q X ≤ (2*r/5)*squares q X + (3*r/5+3/2)*squares q (X.erase i) := by
  have c := cauchy (X.erase i) q
  have y := children (X.erase i) q (q i)
  have t : #(X.erase i) = r := by rw [card_erase_of_mem x,k,Nat.add_sub_cancel]
  rw [t] at c y
  have m : squares q X = q i^2 + squares q (X.erase i) :=
    (add_sum_erase X (fun j => q j^2) x).symm
  rw [cross,← add_sum_erase X q x,m]
  linarith only [c,y]

omit [DecidableEq α] in
lemma choose_first (u : Uniform P r) (q : α → ℝ) [Nonempty α] :
    ∃ c, Choice P q c := by
  classical
  have g : ∀ X ∈ P, ∃ i ∈ X, ∀ j ∈ X, q j^2 ≤ q i^2 :=
    fun X h => exists_max_image X (fun i => q i^2) (card_pos.mp (by rw [u _ h];omega))
  choose! c a b using g
  exact ⟨c,fun X h => ⟨a X h,b X h⟩⟩

def InRange (r d : ℕ) : Prop :=
  2*(r:ℝ)*d/5 + (3*r/5+3/2)*40/39 < (2:ℝ)^r-1

theorem energy_upper (p : P ⊆ V.powerset) (u : Uniform P r) (g : AtMost V P d)
    (e : Expands P r) (v : Choice P q c) :
    ∑ X ∈ P, cross q X ≤
      (2*(r:ℝ)*d/5 + (3*r/5+3/2)*40/39)*squares q V := by
  have a := sum_le_sum fun X x => edge_bound (v X x).1 (u _ x) q
  rw [sum_add_distrib,← mul_sum,← mul_sum] at a
  have b := mul_le_mul_of_nonneg_left (degree_squares p g q) (show 0 ≤ (2:ℝ)*r/5 by positivity)
  have f := mul_le_mul_of_nonneg_left (repeat_bound u e v p)
    (show (0:ℝ) ≤ 3*r/5+3/2 by positivity)
  linarith only [a,b,f]

theorem no_solution (p : P ⊆ V.powerset) (u : Uniform P r) (g : AtMost V P d)
    (e : Expands P r) (m : InRange r d) (r0 : 0 < r) (w : ∀ j ∈ V, 0 ≤ q j)
    (pos : 0 < ∑ j ∈ V, q j) : ¬ Original V P q := by
  have b : ∃ i ∈ V, 0 < q i := by
    by_contra! y
    exact pos.not_ge (sum_nonpos y)
  obtain ⟨i,h,t⟩ := b
  have : Nonempty α := ⟨i⟩
  obtain ⟨c,v⟩ := choose_first u q
  have f : 0 < squares q V := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨_,h,pow_pos t 2⟩
  exact fun a => (mul_lt_mul_of_pos_right m f).not_ge
    ((necessary_energy p w a u r0).trans (energy_upper p u g e v))

end Frankl.FactorCosts
