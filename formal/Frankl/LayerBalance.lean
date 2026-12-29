module

public import Frankl.PairLayer

/-!
# Cancelling the balances on every singleton and pair
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {g : α → α} {l : α}

/-- A choice of a partner for every covered column. Singletons are fixed. -/
def Matching (P : CubeFamily α) (g : α → α) : Prop :=
  ∀ i ∈ covered P, Mate P i (g i)

lemma Deletable.matching (d : Deletable P) : ∃ g, Matching P g := by
  classical
  let g (i : α) := if u : i ∈ covered P then (d.choose_mate u).choose else i
  refine ⟨g,fun i u => ?_⟩
  simp only [g,dite_eq_left u]
  exact (d.choose_mate u).choose_spec.2

lemma Matching.fixed (m : Matching P g) (d : Deletable P) (u : i ∈ covered P) :
    g (g i) = i :=
  (m _ (m i u).symm.first).unique d (m i u).symm

noncomputable def adjusted (V : Finset α) (P : CubeFamily α) (g : α → α) (l : α) :=
  (scale (covered P):ℝ) * mark l P +
    ∑ i ∈ covered P, (occurs P i:ℝ)*mark l (layer V (covered P) i (g i))

lemma Matching.cancel (m : Matching P g) (p : P ⊆ V.powerset) (c : Joined P)
    (d : Deletable P) (u : l ∈ covered P) : adjusted V P g l = 0 := by
  have w := m l u
  have f (i) (hi : i ∈ covered P) : mark l (layer V (covered P) i (g i)) =
      (if i = g l then (scale (covered P):ℝ) else 0) -
      (if i = l then (scale (covered P):ℝ) else 0) := by
    have b : l = g i ↔ i = g l :=
      ⟨fun e => by rw [e,m.fixed d hi],fun e => by rw [e,m.fixed d u]⟩
    rw [layer_pair (covered_sub p) hi (m i hi).symm.first u]
    simp only [b, eq_comm (a:=l) (b:=i)]
  unfold adjusted
  rw [w.balance c d,sum_congr rfl (fun i hi => congrArg ((occurs P i:ℝ)*·) (f i hi))]
  simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',w.symm.first,u,ite_true]
  ring

def repetitions (V : Finset α) (P : CubeFamily α) := 2^(#V + #(covered P) + 1)

lemma occurs_bound (p : P ⊆ V.powerset) (i : α) : occurs P i ≤ 2^#V :=
  (card_le_card ((filter_subset ..).trans p)).trans_eq (card_powerset _)

omit [DecidableEq α] in
lemma scale_bound (U : Finset α) : scale U ≤ 2^#U :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

lemma mark_upper (p : P ⊆ V.powerset) (i : α) : mark i P ≤ 2^#V := by
  have b : (#(P.filter (i ∈ ·)):ℝ) ≤ #P := by exact_mod_cast card_filter_le _ _
  have n : (#P:ℝ) ≤ 2^#V := by exact_mod_cast (card_le_card p).trans_eq (card_powerset _)
  rw [mark_eq]
  linarith only [b,n]

lemma adjusted_bound (p : P ⊆ V.powerset) (g : α → α) (u : l ∈ V) :
    adjusted V P g l < (repetitions V P:ℝ) * 2^#(covered P) := by
  have z : (scale (covered P):ℝ)*mark l P ≤ 2^#(covered P)*(2:ℝ)^#V :=
    (mul_le_mul_of_nonneg_left (mark_upper p l) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast scale_bound (covered P)) (by positivity))
  have f (i) (hi : i ∈ covered P) :
      (occurs P i:ℝ)*mark l (layer V (covered P) i (g i)) ≤ (2:ℝ)^#V * 2^#(covered P) :=
    (mul_le_mul_of_nonneg_left (layer_upper (j:=g i) (covered_sub p) hi u)
      (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast occurs_bound p i) (by positivity))
  have b := add_le_add z (sum_le_sum f)
  rw [sum_const,nsmul_eq_mul] at b
  refine lt_of_le_of_lt b ?_
  have j : (#(covered P):ℝ)+1 ≤ 2^#(covered P) := by
    exact_mod_cast (show #(covered P)+1 ≤ 2^#(covered P) from Nat.lt_two_pow_self)
  unfold repetitions
  push_cast
  rw [pow_succ,pow_add]
  have r : (0:ℝ) < 2^#V*2^#(covered P)*2^#(covered P) := by positivity
  linarith only [r,mul_le_mul_of_nonneg_right j
    (show (0:ℝ) ≤ 2^#V * 2^#(covered P) by positivity)]

end Frankl.AtomFC
