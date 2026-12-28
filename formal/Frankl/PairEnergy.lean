module

public import Frankl.PetalBound

/-!
# A quadratic obstruction shared by all uniform systems
-/

@[expose] public section
namespace Frankl.FactorCosts
open Finset LocalWeights StopEvents Classes SingleFace Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {q : α → ℝ} {r d : ℕ}

def Uniform (P : CubeFamily α) (r : ℕ) := ∀ X ∈ P, #X = r+1

def AtMost (V : Finset α) (P : CubeFamily α) (d : ℕ) :=
  ∀ i ∈ V, #(P.filter (i ∈ ·)) ≤ d

lemma size_on_link (u : Uniform P r) {T : Finset α}
    (z : T ∈ link P i) : #T = r := by
  obtain ⟨X,x,rfl⟩ := mem_image.mp z
  obtain ⟨a,b⟩ := mem_filter.mp x
  rw [card_erase_of_mem b,u X a,Nat.add_sub_cancel]

lemma erase_inj (P : CubeFamily α) (i : α) :
    Set.InjOn (fun X : Finset α => X.erase i) (↑(P.filter (i ∈ ·)) : Set _) := by
  intro X x Y y h
  exact (insert_erase (mem_filter.mp x).2).symm.trans
    ((congrArg (insert i) h).trans (insert_erase (mem_filter.mp y).2))

lemma local_energy (p : P ⊆ V.powerset) (w : ∀ j ∈ V, 0 ≤ q j)
    (o : Original V P q) (hi : i ∈ V) (u : Uniform P r) (z : 0 < r) :
    ((2:ℝ)^r-1)*q i ≤ ∑ X ∈ P with i ∈ X, ∑ j ∈ X.erase i, q j := by
  have n : ∅ ∉ link P i := by
    intro h
    have k := size_on_link u h
    rw [card_empty] at k
    exact z.ne k
  have g := original_price p w o hi n
  have v : ∑ W ∈ link P i, price q W =
      (∑ X ∈ P with i ∈ X, ∑ j ∈ X.erase i, q j) / ((2:ℝ)^r-1) := by
    rw [sum_congr (rfl : link P i = link P i) (g:=fun W => (∑ j ∈ W, q j)/((2:ℝ)^r-1))
      (fun W h => by rw [price,size_on_link u h]),link,sum_image (erase_inj P i),← sum_div]
  rw [v] at g
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr (one_lt_pow₀ (by norm_num) z.ne'))).mp g

lemma incidence (p : P ⊆ V.powerset) (f : Finset α → α → ℝ) :
    ∑ i ∈ V, ∑ X ∈ P with i ∈ X, f X i =
    ∑ X ∈ P, ∑ i ∈ X, f X i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun X x => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp (p x))]

noncomputable def squares (q : α → ℝ) (X : Finset α) := ∑ i ∈ X, q i ^ 2

lemma degree_squares (p : P ⊆ V.powerset) (g : AtMost V P d) (q : α → ℝ) :
    ∑ X ∈ P, squares q X ≤ (d:ℝ)*squares q V := by
  unfold squares
  rw [← incidence p (fun _ i => q i ^ 2),mul_sum]
  refine sum_le_sum fun i h => ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast g i h) (sq_nonneg _)

noncomputable def cross (q : α → ℝ) (X : Finset α) := (∑ i ∈ X, q i)^2 - squares q X

lemma cross_eq (q : α → ℝ) (X : Finset α) :
    ∑ i ∈ X, q i * (∑ j ∈ X.erase i, q j) = cross q X := by
  rw [cross,squares,pow_two,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase X q hi]
  ring

theorem necessary_energy (p : P ⊆ V.powerset) (w : ∀ j ∈ V, 0 ≤ q j)
    (o : Original V P q) (u : Uniform P r) (z : 0 < r) :
    ((2:ℝ)^r-1)*squares q V ≤ ∑ X ∈ P, cross q X := by
  calc
    _ ≤ ∑ i ∈ V, ∑ X ∈ P with i ∈ X, q i * ∑ j ∈ X.erase i, q j := by
      rw [squares,mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum,pow_two,← mul_assoc,mul_comm _ (q i)]
      exact mul_le_mul_of_nonneg_left (local_energy p w o hi u z) (w _ hi)
    _ = _ := by
      rw [incidence p (fun X i => q i * ∑ j ∈ X.erase i, q j)]
      exact sum_congr rfl fun X _ => cross_eq q X

end Frankl.FactorCosts
