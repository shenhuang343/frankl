module

public import Frankl.ResidualTests

/-!
# A finite combination with zero bias on all covered columns
-/

@[expose] public section
namespace Frankl.AtomFC
open Finset LocalWeights StopEvents Classes SingleFace EqualFaces Restricted SmallExtension

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


def bits (V : Finset α) (P : CubeFamily α) :=
  #V + #(covered P) + 1 + (#(leftOver V P)-1)^2

def choice (V : Finset α) (P : CubeFamily α) (g : α → α)
    (T : α → CubeFamily α) (i : α) :=
  if i ∈ covered P then layer V (covered P) i (g i) else box (T i) (covered P).powerset

def copies (V : Finset α) (P : CubeFamily α) (a : α → ℕ) (i : α) :=
  if i ∈ covered P then occurs P i else repetitions V P * a i

variable {T : α → CubeFamily α} {a : α → ℕ} {g : α → α}

lemma scale_fit (V : Finset α) (P : CubeFamily α) : scale (covered P) - 1 ≤ 2^bits V P := by
  apply (Nat.sub_le ..).trans ((scale_bound _).trans _)
  exact Nat.pow_le_pow_right (by decide) (by unfold bits;omega)

lemma copy_fit (p : P ⊆ V.powerset) (b : ∀ i ∈ leftOver V P, a i ≤ 2^((#(leftOver V P)-1)^2))
    (hi : i ∈ V) : copies V P a i ≤ 2^bits V P := by
  unfold copies
  split
  · exact (occurs_bound p i).trans (Nat.pow_le_pow_right (by decide) (by unfold bits;omega))
  next n =>
    rw [bits,pow_add]
    exact Nat.mul_le_mul_left _ (b _ (mem_sdiff.mpr ⟨hi,n⟩))

lemma choice_fit (p : P ⊆ V.powerset) (d : Deletable P) (m : Matching P g)
    (t : ∀ i ∈ leftOver V P,
      Simple (leftOver V P) (P ∩ (leftOver V P).powerset) i (T i)) (hi : i ∈ V) :
    choice V P g T i ⊆ V.powerset ∧ Joined (choice V P g T i) ∧ P ⊆ choice V P g T i := by
  unfold choice
  split
  next h => exact ⟨layer_fit,layer_closed _ _ _ _,(m i h).layer_in p d⟩
  next n => exact test_lift p d rfl (t _ (mem_sdiff.mpr ⟨hi,n⟩))

noncomputable def value (V : Finset α) (P : CubeFamily α) (a : α → ℕ)
    (T : α → CubeFamily α) (j : α) :=
  (scale (covered P):ℝ) * mark j P + ∑ i ∈ V, (a i:ℝ) * mark j (T i)

lemma value_sum (p : P ⊆ V.powerset) (g : α → α) (a : α → ℕ) (T : α → CubeFamily α)
    (j : α) :
    value V P (copies V P a) (choice V P g T) j = adjusted V P g j +
      ∑ i ∈ leftOver V P, ((repetitions V P * a i:ℕ):ℝ) *
        mark j (box (T i) (covered P).powerset) := by
  have e := sum_union (apart V P).symm
    (f:=fun i => (copies V P a i:ℝ)*mark j (choice V P g T i))
  rw [union_comm,parts p] at e
  unfold value adjusted
  rw [e,← add_assoc]
  congr 1
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    simp only [copies,choice,ite_eq_left hi]
  refine sum_congr rfl fun i hi => ?_
  simp only [copies,choice,ite_eq_right (mem_sdiff.mp hi).2]

def Valid (V : Finset α) (P : CubeFamily α) (a : α → ℕ)
    (T : α → CubeFamily α) :=
  (∀ i ∈ V, T i ⊆ V.powerset ∧ Joined (T i) ∧ P ⊆ T i) ∧
  (∀ i ∈ V, a i ≤ 2^bits V P) ∧
  (∀ j ∈ covered P, value V P a T j = 0) ∧
  (∀ j ∈ leftOver V P, value V P a T j < 0)

theorem plan (p : P ⊆ V.powerset) (c : Joined P) (d : Deletable P)
    (f : ¬ Certificate (leftOver V P) (P ∩ (leftOver V P).powerset)) :
    ∃ a T, Valid V P a T := by
  obtain ⟨g,m⟩ := d.matching
  obtain ⟨T,a,t,b,h⟩ := unit_decrease inter_subset_right f
  refine ⟨copies V P a,choice V P g T,fun i hi => choice_fit p d m t hi,
    fun i hi => copy_fit p b hi,?_,?_⟩
  · intro j hj
    rw [value_sum p,m.cancel p c d hj,zero_add]
    exact sum_eq_zero fun i hi => by rw [test_zero (V:=V) rfl (t i hi).fit hj,mul_zero]
  intro j hj
  rw [value_sum p]
  have v := test_fall (V:=V) (P:=P) rfl (fun i hi => (t i hi).fit) hj (h _ hj)
  linarith only [v,adjusted_bound p g (mem_sdiff.mp hj).1]

end Frankl.AtomFC
