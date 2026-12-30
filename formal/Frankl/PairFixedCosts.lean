module

public import Frankl.PairStackTest

/-!
# Weights and levels after fixing one or two marks
-/

@[expose] public section
namespace Frankl.PairCore
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}

lemma fixed_level (o : i ∉ V) (a : A ⊆ V.powerset) :
    QuarterFC.level (insert i V) (fixedAt i A) = QuarterFC.level V A/2 := by
  rw [QuarterFC.level,fixed_card o a,card_insert_of_notMem o,pow_succ,QuarterFC.level]
  ring

lemma fixed_cost (o : i ∉ V) (a : A ⊆ V.powerset) (f : α → ℝ) :
    cash (insert i V) (fixedAt i A) f =
      (QuarterFC.level V A*f i+cash V A f)/2 := by
  have h : cash V ∅ f = 0 := by simp [cash_score,score,mark]
  rw [fixed_eq,cash_split o (empty_subset _) a,h]
  simp [QuarterFC.level]

lemma together_level (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (a : A ⊆ V.powerset) :
    QuarterFC.level (insert p (insert q V)) (together p q A) = QuarterFC.level V A/4 := by
  rw [together,fixed_level (by simp [op,pq]) (fixed_fit q a),fixed_level oq a]
  ring

lemma together_cost (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (a : A ⊆ V.powerset)
    (f : α → ℝ) :
    cash (insert p (insert q V)) (together p q A) f =
      (QuarterFC.level V A*(f p+f q)+cash V A f)/4 := by
  rw [together,fixed_cost (by simp [op,pq]) (fixed_fit q a),fixed_level oq a,fixed_cost oq a]
  ring

lemma together_swap (p q : α) (A : CubeFamily α) :
    together p q A = together q p A := by
  ext X
  simp only [together_mem,insert_comm p q]

lemma one_test (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (u : Extensions (insert p (insert q V)) (together p q A) f)
    (a : A ⊆ D) (d : Cut V D) :
    f p*(2-QuarterFC.level V D) ≤ QuarterFC.level V D*f q+cash V D f := by
  have h : together p q A ⊆ stack p (insert q V).powerset (fixedAt q D) :=
    (image_mono (insert p) (image_mono (insert q) a)).trans subset_union_right
  have g := upper_test (by simp [op,pq]) (fixed_cut q d) u h
  rw [fixed_level oq d.fit,fixed_cost oq d.fit] at g
  linarith only [g]

lemma principal_test (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (u : Extensions (insert p (insert q V)) (together p q A) f)
    (a : A ⊆ D) (d : Cut V D) :
    (f p+f q)*(1-QuarterFC.level V D) ≤ cash V D f := by
  have h := one_test op oq pq u a d
  rw [together_swap p q,insert_comm p q V] at u
  linarith only [h,one_test oq op pq.symm u a d]

end Frankl.PairCore
