module

public import Frankl.GeneratorLevels

/-!
# The binary cost of the omissions in each class
-/

@[expose] public section
namespace Frankl.ClassAverage
open Finset LocalWeights AverageGap Real CommonBinary ConeGap UnionImage StopEvents

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


noncomputable def omissions (j : ℕ) := 2*(Frankl.F j:ℝ) / j

lemma holes (A : CubeFamily α) (X : Finset α) :
    ∑ y ∈ gens A X, #(X \ y) ≤ Frankl.F #(gens A X) := by
  have s : gens A X ⊆ X.powerset :=
    fun _ h => mem_powerset.mpr (mem_gens.mp h).1
  have z := (gen_holes A X).total_size
  rwa [sum_image (dual_inj s),card_image_of_injOn (dual_inj s)] at z

lemma individual (x : X ∈ A) (k n : ℕ) :
    k + 2*(#X:ℝ) - n - omissions #(gens A X) ≤
    ∑ y ∈ gens A X, Classes.w A y * (k + 2*(#y:ℝ) - n) := by
  have u : ∑ y ∈ gens A X, Classes.w A y * (2*(#(X \ y):ℝ)) ≤
      omissions #(gens A X) := by
    have s : (∑ y ∈ gens A X, (#(X \ y):ℝ)) ≤ Frankl.F #(gens A X) := by
      exact_mod_cast holes A X
    rw [sum_congr (rfl : gens A X = _) (fun y h =>
      congrArg (· * (2*(#(X \ y):ℝ))) (Classes.value x h)),← mul_sum,← mul_sum]
    unfold omissions
    have p : 0 < (#(gens A X):ℝ) := by exact_mod_cast gen_pos A X
    field_simp
    linarith only [s]
  have e : (∑ y ∈ gens A X, Classes.w A y * (k+2*(#y:ℝ)-n)) +
      (∑ y ∈ gens A X, Classes.w A y * (2*(#(X \ y):ℝ))) =
      k+2*(#X:ℝ)-n := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ y ∈ gens A X, Classes.w A y * (k+2*(#X:ℝ)-n) := by
        apply sum_congr rfl
        intro y h
        have t : (#(X \ y):ℝ) + #y = #X := by
          exact_mod_cast card_sdiff_add_card_eq_card (mem_gens.mp h).1
        rw [← t]
        ring
      _ = _ := by rw [← sum_mul,Classes.mass x,one_mul]
  linarith only [u,e]

theorem by_classes {k : ℕ} (a : A ⊆ V.powerset) (c : Closed A)
    (p : Expansion #V #(domain A) k) :
    ∑ X ∈ A, (k + 2*(#X:ℝ) - #V - omissions #(gens A X)) ≤ 0 := by
  have z := levels c p
  rw [Classes.by_class a _ (fun y t => by rw [Classes.absent t,zero_mul])] at z
  exact (sum_le_sum fun _ h => individual h k #V).trans z

lemma dual_size (p : P ⊆ V.powerset) : #(dual V P) = #P := card_image_of_injOn (dual_inj p)

theorem aggregate {k : ℕ} (p : P ⊆ V.powerset) (c : Joined P)
    (s : Expansion #V #(cone V P) k) :
    (#P:ℝ)*(#V+k) ≤ 2*mass P + ∑ X ∈ dual V P, omissions #(gens (dual V P) X) := by
  rw [← opposite p c] at s
  have z := by_classes (dual_cube V P) (dual_closed V c) s
  rw [sum_sub_distrib,dual,sum_image (dual_inj p)] at z
  have e : ∑ X ∈ P, (k + 2*(#(V \ X):ℝ) - #V) =
      (#P:ℝ)*(#V+k) - 2*mass P := by
    unfold mass
    rw [← nsmul_eq_mul,← sum_const, mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro X x
    have v : (#(V \ X):ℝ) + #X = #V := by
      exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp (p x))
    linarith only [v]
  rw [e] at z
  unfold dual
  linarith only [z]


end Frankl.ClassAverage
