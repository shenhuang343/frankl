module

public import Frankl.PairFourCap

/-!
# Forcing the same two sections when three directions are fixed
-/

@[expose] public section
namespace Frankl.PairFour
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

theorem three (w : Case V A f D U) (n : #(V \ U) = 3) (e : lack V D = 1/8) :
    Form V A := by
  obtain ⟨i,h,E,r,d⟩ := choose w n
  have m := (mem_sdiff.mp h).1
  have p := promote w e h d r
  have l := d.large r p steep47
  have a : lack (V.erase i) E ≤ 1/16 := by linarith only [e,w.fixed h,d.upper]
  obtain ⟨k,_,z,_⟩ := cut_scaled d.cut (upper_size w m)
  norm_num at z
  have b : (15:ℝ) < k := by linarith only [l,z]
  have g : (16:ℝ) ≤ k := by exact_mod_cast (show 15 < k by exact_mod_cast b)
  have v : Small (V.erase i) E :=
    ⟨d.cut,upper_size w m,by linarith only [a,g,z],(d.toSide.cost p).trans_lt (d.shortfall_pos r)⟩
  have j : (V \ U).erase i ⊆ V.erase i := erase_subset_erase _ sdiff_subset
  apply finish w m j (erase_subset ..) _ _ v d.contains
  · rw [card_erase_of_mem h,n]
  linarith only [(sections w.cut.fit m).1,w.support.fixed i h,e]

theorem necessary (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (e : Base V A)
    (fail : ¬FC (insert p (insert q V)) (together p q A)) : Form V A := by
  obtain ⟨_,_,_,w⟩ := obtain_case op oq pq e fail
  rcases w.fork with ⟨a,b⟩|⟨a,b,i,h,t⟩
  · exact three w a b
  exact two w a b h t


end Frankl.PairFour
