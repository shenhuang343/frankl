module

public import Frankl.PairFourSections

/-!
# Two fixed directions and the choice of a third direction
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

lemma upper_size (w : Case V A f D U) (m : i ∈ V) : #(V.erase i) ≤ 8 := by
  rw [card_erase_of_mem m]
  have := w.small
  omega

theorem two (w : Case V A f D U) (a : #(V \ U) = 2) (e : lack V D = 5/32)
    (h : i ∈ U) (u : lack (V.erase i) (face₁ i (V.erase i) D) = 1/16) :
    Form V A := by
  have m := w.support.sub h
  have j := erase_free V h
  have b := split_high w.cut m
  have q := sections w.cut.fit m
  have l : lack (V.erase i) (face₀ (V.erase i) D) = 1/4 := by linarith only [q.1,q.2,e,u]
  refine finish w m j Subset.rfl a l ⟨b,upper_size w m,u,?_⟩
    (fun _ y => mem_face₁.mpr ⟨(mem_face₁.mp y).1,w.above (mem_face₁.mp y).2⟩)
  have r := lower_sum b (f:=f)
    (fun _ t => w.min47 (by linarith only [e]) _ (mem_of_mem_erase t))
  have v := w.positive_section m (w.support.active _ h)
  rw [u] at v ⊢
  linarith only [w.weights.upper m,r,v]

lemma choose (w : Case V A f D U) (a : #(V \ U) = 3) :
    ∃ i ∈ V \ U, ∃ E, f i < 25 ∧ Tight V A f i E := by
  have r : (∑ i ∈ V \ U, f i) < 75 := by
    by_contra! h
    have l := lower_sum (w.support.cut w.cut) (f:=f)
      (fun _ y => w.floor _ (w.support.sub y))
    have z := total_pos (w.support.cut w.cut)
    linarith only [l,z,w.residual w.support,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (lack_bounds (w.support.cut w.cut).fit).1]
  by_contra! n
  have g : ∑ _ ∈ V \ U, (25:ℝ) ≤ ∑ i ∈ V \ U, f i := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨E,b⟩ := w.weights.tight (mem_sdiff.mp hi).1
    by_contra! k
    exact n i hi E k b
  rw [sum_const,nsmul_eq_mul,a] at g
  norm_num at g
  exact r.not_ge g


end Frankl.PairFour
