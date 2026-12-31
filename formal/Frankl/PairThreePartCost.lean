module

public import Frankl.PairThreeBonus

/-!
# The contribution of each of the eight patterns
-/

@[expose] public section
namespace Frankl.PairThree
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma Chosen.sub (c : Chosen V A f D U i E) : U ⊆ V.erase i :=
  subset_erase.mpr ⟨c.support.sub,c.off⟩

lemma Chosen.removed (_c : Chosen V A f D U i E) : V.erase i \ U = (V \ U).erase i := by
  ext j
  simp only [mem_sdiff,mem_erase,and_assoc]

lemma Chosen.two (c : Chosen V A f D U i E) : #(V.erase i \ U) = 2 := by
  rw [c.removed,card_erase_of_mem c.fixed,c.count]

lemma critical_pay (a : 0 ≤ r) (p : Admissible y s)
    (b : y ≤ 1/12+3/2*r) (h : y ≤ 53/200) : 74*y-47/2*s ≤ 66*r := by
  rcases le_total y (1/12) with l|l
  · have n : 0 ≤ y := by
      obtain ⟨m,k,_,t,_⟩ := p
      apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < 2^m by positivity)
      rw [t]
      positivity
    linarith only [a,n,p.before l]
  rcases le_total y (1/6) with t|t
  · linarith only [t,b,(p.after l (by linarith only [t])).1]
  linarith only [b,h,p.plate t (by linarith only [h])]

noncomputable def portion (U : Finset α) (G : CubeFamily α) (f : α → ℝ) (X : Finset α) :=
  net U (part U X G) f (24+2*(∑ a ∈ X, f a))

lemma Chosen.part_bound (c : Chosen V A f D U i E) (v : Side V A j G) (x : X ⊆ V \ U) :
    portion (U.erase j) G f X ≤ (24+50*#X)*lack (U.erase j) (part (U.erase j) X G) -
      47/2*rim (U.erase j) (part (U.erase j) X G) := by
  have d := part_cut (erase_subset_erase j c.support.sub) v.cut X
  have a := lower_sum d (f:=f) (fun k hk => c.high_floor k (c.support.sub (mem_of_mem_erase hk)))
  have b : ∑ k ∈ X, f k ≤ ∑ _ ∈ X, (25:ℝ) :=
    sum_le_sum fun _ hk => c.weights.upper (mem_sdiff.mp (x hk)).1
  rw [sum_const,nsmul_eq_mul] at b
  unfold portion net
  linarith only [a,mul_le_mul_of_nonneg_right b (lack_bounds d.fit).1]

lemma Chosen.empty_part (c : Chosen V A f D U i E) (v : Side V A j G) :
    portion (U.erase j) G f ∅ ≤ 24 := by
  have a := c.part_bound v (empty_subset _)
  have d := part_cut (erase_subset_erase j c.support.sub) v.cut ∅
  rw [card_empty,Nat.cast_zero] at a
  linarith only [a,(lack_bounds d.fit).2,total_pos d]

lemma Chosen.special_part (c : Chosen V A f D U i E) (hj : j ∈ U) (v : Side V A j G) :
    portion (U.erase j) G f {i} ≤ 66*bonus (V.erase i) U E := by
  have a := c.part_bound v (singleton_subset_iff.mpr c.fixed)
  rw [card_singleton,Nat.cast_one] at a
  have d := part_cut (erase_subset_erase j c.support.sub) v.cut {i}
  obtain ⟨k,g⟩ := ratio_two c.sub c.two c.tight.cut
  have r := critical_pay (bonus_pos c.tight.cut U) d.profile
    (by linarith only [c.critical hj v,k,c.plus_rest])
    (by linarith only [c.critical hj v,g,c.four_rest])
  linarith only [a,r]


end Frankl.PairThree
