module

public import Frankl.PentagonRange

/-!
# Six possible weights from column closure sizes
-/

@[expose] public section
namespace Frankl.EndpointFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC DeepFC TripleFC AtomFC EqualFaces QuarterFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def table (n : ℕ) : ℕ :=
  if n ≤ 9 then 75 else if n ≤ 10 then 81 else if n ≤ 11 then 86 else
  if n ≤ 12 then 90 else if n ≤ 13 then 97 else 100

noncomputable def weight6 (n : ℕ) : ℝ := table n

lemma table_monotone : Monotone table := by
  intro a b h
  unfold table
  split_ifs <;> omega

lemma nondecreasing : Monotone weight6 :=
  fun _ _ h => Nat.cast_le.mpr (table_monotone h)

lemma weight_low (n : ℕ) : 75 ≤ weight6 n := by
  have t := nondecreasing (Nat.zero_le n)
  norm_num [weight6,table] at t ⊢
  exact t

lemma weight_high (n : ℕ) : weight6 n ≤ 100 := by
  have t : table n ≤ 100 := by unfold table;split_ifs <;> decide
  unfold weight6
  exact_mod_cast t

lemma w9 {n : ℕ} (h : n ≤ 9) : weight6 n ≤ 75 := by
  apply (nondecreasing h).trans
  norm_num [weight6,table]
lemma w10 {n : ℕ} (h : n ≤ 10) : weight6 n ≤ 81 := by
  apply (nondecreasing h).trans
  norm_num [weight6,table]
lemma w11 {n : ℕ} (h : n ≤ 11) : weight6 n ≤ 86 := by
  apply (nondecreasing h).trans
  norm_num [weight6,table]
lemma w12 {n : ℕ} (h : n ≤ 12) : weight6 n ≤ 90 := by
  apply (nondecreasing h).trans
  norm_num [weight6,table]
lemma w13 {n : ℕ} (h : n ≤ 13) : weight6 n ≤ 97 := by
  apply (nondecreasing h).trans
  norm_num [weight6,table]
lemma q10 {n : ℕ} (h : 10 ≤ n) : 81 ≤ weight6 n := by
  apply le_trans _ (nondecreasing h)
  norm_num [weight6,table]
lemma q11 {n : ℕ} (h : 11 ≤ n) : 86 ≤ weight6 n := by
  apply le_trans _ (nondecreasing h)
  norm_num [weight6,table]
lemma q12 {n : ℕ} (h : 12 ≤ n) : 90 ≤ weight6 n := by
  apply le_trans _ (nondecreasing h)
  norm_num [weight6,table]
lemma q13 {n : ℕ} (h : 13 ≤ n) : 97 ≤ weight6 n := by
  apply le_trans _ (nondecreasing h)
  norm_num [weight6,table]
lemma q14 {n : ℕ} (h : 14 ≤ n) : 100 ≤ weight6 n := by
  apply le_trans _ (nondecreasing h)
  norm_num [weight6,table]

structure Bill (V : Finset α) (D : CubeFamily α) (w : ℕ) (m : α → ℕ) : Prop
    extends CutFive V D where
  lowFee : 9 ≤ w
  highFee : w ≤ #D
  rest : ∀ i ∈ V, 12 ≤ m i + #(withoutCol D i)
  lift : ∀ i ∈ V, w ≤ m i + 2*#(withoutCol D i)
  shift : ∀ i ∈ V, mark i D = #D → m i ≤ 13 →
    ∀ j ∈ V, i ≠ j →
      13 ≤ m j + #(withoutCol D j) ∧ w+3 ≤ m j + #(withoutCol D j) ∧
        (m i = 12 → w+6 ≤ m j + #(withoutCol D j))

def Paid6 (V : Finset α) (D : CubeFamily α) (w : ℕ) (m : α → ℕ) :=
  weight6 w*(32-#D) ≤ score V (weight6 ∘ m) D

end Frankl.EndpointFC
