module

public import Frankl.PairWitness

/-!
# Filling one upper face in a minimal violation
-/

@[expose] public section
namespace Frankl.PairOpt
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}

lemma split_lack (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) :
    2*lack (insert i V) (stack i A B) = lack V A+lack V B := by
  unfold lack
  linarith only [size_split o a b]

lemma split_cash (o : i ∉ V) (a : A ⊆ V.powerset) (b : B ⊆ V.powerset) (f : α → ℝ) :
    2*cash (insert i V) (stack i A B) f =
    (lack V A-lack V B)*f i + cash V A f + cash V B f := by
  rw [cash_split o a b]
  unfold lack
  ring

lemma split_low (d : Cut V D) (hi : i ∈ V) : Cut (V.erase i) (face₀ (V.erase i) D) :=
  (show Cut (insert i (V.erase i)) D by rwa [insert_erase hi]).low

lemma split_high (d : Cut V D) (hi : i ∈ V) : Cut (V.erase i) (face₁ i (V.erase i) D) :=
  (show Cut (insert i (V.erase i)) D by rwa [insert_erase hi]).high

lemma reassemble (a : D ⊆ V.powerset) (hi : i ∈ V) :
    D = stack i (face₀ (V.erase i) D) (face₁ i (V.erase i) D) :=
  EdgeStability.split (notMem_erase i V) (by rwa [insert_erase hi])

theorem Violation.positive_section (w : Violation V A f D) (hi : i ∈ V)
    (m : imbalance V D i < lack V D) :
    cash (V.erase i) (face₁ i (V.erase i) D) f <
      (75+f i)*lack (V.erase i) (face₁ i (V.erase i) D) := by
  let S := V.erase i
  let B := face₀ S D
  let G := face₁ i S D
  have o : i ∉ S := notMem_erase i V
  have b : Cut S B := split_low w.cut hi
  have g : Cut S G := split_high w.cut hi
  have z : D = stack i B G := reassemble w.cut.fit hi
  let E := stack i B S.powerset
  have h : D ⊆ E := z.le.trans (union_subset_union Subset.rfl (image_mono _ g.fit))
  have p : insert i S = V := insert_erase hi
  have a : Cut V E := p ▸ cut_stack i b (cut_cube S) b.fit
  have l := split_lack o b.fit g.fit
  have k := split_cash o b.fit g.fit f
  rw [p,← z] at l k
  have t := split_lack o b.fit (cut_cube S).fit
  have q := split_cash o b.fit (cut_cube S).fit f
  rw [p,lack_cube] at t
  rw [p,lack_cube,cash_cube] at q
  have v : 0 < lack S G := by
    dsimp only [S,G]
    rw [(sections w.cut.fit hi).2]
    exact sub_pos.mpr m
  have j : 75*lack V E ≤ cash V E f := by
    by_contra! u
    have eq : D = stack i B S.powerset := w.minimal E h a u
    rw [← eq] at t
    linarith only [v,t,l]
  change cash S G f < (75+f i)*lack S G
  unfold E at j
  linarith only [k,l,q,t,j,w.fails]

theorem Violation.separated (w : Violation V A f D)
    (l : ∀ j ∈ V, L ≤ f j) (p : Steep b L) (hi : i ∈ V)
    (m : imbalance V D i < lack V D) :
    b < lack V D - imbalance V D i := by
  rw [← (sections w.cut.fit hi).2]
  by_contra! h
  have d := split_high w.cut hi
  have v := (lack_bounds d.fit).1
  have e := (p v h d.profile).trans
    (lower_sum d fun j hj => l j (mem_of_mem_erase hj))
  linarith only [e,w.positive_section hi m,mul_le_mul_of_nonneg_right (w.weights.upper hi) v]


end Frankl.PairOpt
