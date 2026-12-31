module

public import Frankl.PairExactCharge

/-!
# The two sections of a maximal failure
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

lemma lower_section (c : Chosen V A f D U i E) (a : AtLeast V A) :
    face₀ (V.erase i) D = touch (V.erase i) (V.erase i \ U) := by
  ext X
  rw [mem_face₀,touch_iff]
  constructor
  · rintro ⟨x,b⟩
    refine ⟨x,?_⟩
    by_contra! h
    have u : X ⊆ U := by
      intro k y
      by_contra z
      exact h k (mem_sdiff.mpr ⟨x y,z⟩) y
    have t := mem_face₀.mpr ⟨u,b⟩
    rw [empty_zero c a] at t
    exact notMem_empty _ t
  rintro ⟨x,k,z,y⟩
  obtain ⟨e,f⟩ := mem_sdiff.mp z
  exact ⟨x,c.fixed_member (mem_sdiff.mpr ⟨mem_of_mem_erase e,f⟩)
    (x.trans (erase_subset ..)) y⟩

theorem shape (c : Chosen V A f D U i E) (a : AtLeast V A) :
    A = gate i (V.erase i) (V.erase i \ U) E := by
  rw [saturated c a,combined,lower_section c a]
  rfl

lemma missing_upper (c : Chosen V A f D U i E) (a : AtLeast V A) :
    #((V.erase i).powerset \ E) = first #(V.erase i) := by
  let n := #(V.erase i)
  let k := #((V.erase i).powerset \ E)
  have e : (k:ℝ) / 2^n = lack (V.erase i) E := by
    rw [div_eq_iff (by positivity)]
    exact missing_count c.tight.cut.fit
  have x := one_more c a
  rw [no_extra c a,← e] at x
  have y := above_crossing c
  rw [← e] at y
  obtain ⟨p,q⟩ := strictly_inside n
  unfold lo at p
  unfold PairLimits.hi at q
  have h : (k:ℝ)/2^n < ((first n:ℝ)+1)/2^n := by
    rw [add_div]
    have b : (first n:ℝ)/(2*2^n) = (first n:ℝ)/2^n/2 := by field_simp
    rw [b] at p
    change (k:ℝ)/2^n-0/4-1/2^n < _ at x
    linarith only [x,p]
  have l : ((first n:ℝ)-1)/2^n < (k:ℝ)/2^n := by
    have b : ((first n:ℝ)-1)/(2*2^n) = ((first n:ℝ)-1)/2^n/2 := by field_simp
    rw [b] at q
    linarith only [y,q]
  rw [div_lt_div_iff_of_pos_right (by positivity)] at h l
  have b : k < first n+1 := by exact_mod_cast h
  have r : first n < k+1 := by exact_mod_cast (sub_lt_iff_lt_add.mp l)
  change k = first n
  omega


end Frankl.PairMorphology
