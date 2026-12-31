module

public import Frankl.PairOnePoint

/-!
# The cost of a nonempty proper trace on the free coordinates
-/

@[expose] public section
namespace Frankl.PairMorphology
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}

lemma nonempty_cost (d : Cut U D)
    (l : 0 < QuarterFC.level U D) (u : QuarterFC.level U D < 1) :
    1/2^#U ≤ QuarterFC.level U D ∧ (#U:ℝ)/2^#U ≤ rim U D := by
  have p : (0:ℝ) < 2^#U := by positivity
  rw [QuarterFC.level,lt_div_iff₀ p,zero_mul] at l
  rw [QuarterFC.level,div_lt_iff₀ p,one_mul] at u
  have a : 0 < #D := by exact_mod_cast l
  have b : #D < 2^#U := by exact_mod_cast u
  have c := card_sdiff_add_card_eq_card d.fit
  rw [card_powerset] at c
  have m := nonempty_boundary (show 0 < #(U.powerset \ D) by omega)
    (show #(U.powerset \ D) < 2^#U by omega)
  have e : (#U:ℝ) ≤ phi #U #(U.powerset \ D) := by exact_mod_cast m
  refine ⟨div_le_div_of_nonneg_right ?_ p.le,div_le_div_of_nonneg_right
    (e.trans (profile_mark d.fit d.rises)) p.le⟩
  exact_mod_cast a

lemma sheet_count (c : Chosen V A f D U i E) : #(V.erase i) = #U+2 := by
  have x := card_sdiff_add_card_eq_card c.sub
  rw [c.two] at x
  omega

lemma trace_cost (c : Chosen V A f D U i E) (h : 0 < hole U D) :
    1/2^#(V.erase i) ≤ hole U D/4 ∧
    (#(V.erase i):ℝ)/2^#(V.erase i) ≤ edge U D/4+hole U D/2 := by
  have k : hole U D < 1 := by linarith only [c.tiny]
  obtain ⟨a,b⟩ := nonempty_cost c.bottom h k
  change _ ≤ hole U D at a
  change _ ≤ edge U D at b
  rw [sheet_count c,pow_add,Nat.cast_add,Nat.cast_ofNat]
  rw [div_mul_eq_div_div,div_mul_eq_div_div,add_div,
    show (2:ℝ)/2^#U=2*(1/2^#U) by ring]
  constructor <;> linarith only [a,b]


end Frankl.PairMorphology
