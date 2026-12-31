module

public import Frankl.PairSecondDirections

/-!
# The partition into four fixed, five further and at most five free columns
-/

@[expose] public section
namespace Frankl.PairSecond
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour PairCounting PairAll

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

structure Parts (V : Finset α) (E : CubeFamily α) (U W : Finset α) : Prop where
  support : Support V E U
  sub : W ⊆ U
  full : ∀ i ∈ W, imbalance V E i = 1/512
  free : ∀ i ∈ U \ W, imbalance V E i = 0

lemma Narrow.parts (d : Narrow V E) : ∃ U W, Parts V E U W := by
  classical
  obtain ⟨U,u⟩ := support_exists d.cut
  refine ⟨U,U.filter (fun i => imbalance V E i = 1/512),u,filter_subset ..,
    fun _ hi => (mem_filter.mp hi).2,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  have z := u.active i a
  rw [d.size] at z
  exact ((d.pattern (u.sub a)).resolve_left (ne_of_lt z)).resolve_left
    (fun x => b (mem_filter.mpr ⟨a,x⟩))

lemma Parts.total (t : Parts V E U W) (d : lack V E = 31/512) :
    512*rim V E = 31*(#(V \ U):ℝ)+#W := by
  have z : ∑ i ∈ V \ U, imbalance V E i = ∑ _ ∈ V \ U, (31/512:ℝ) :=
    sum_congr rfl fun i h => (t.support.fixed i h).trans d
  have g : ∑ i ∈ W, imbalance V E i = ∑ _ ∈ W, (1/512:ℝ) :=
    sum_congr rfl t.full
  have b : ∑ i ∈ U \ W, imbalance V E i = 0 := sum_eq_zero t.free
  have e := sum_sdiff t.support.sub (f:=fun i => imbalance V E i)
  rw [← sum_sdiff t.sub,z,b,g,zero_add,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at e
  rw [← entries]
  change 512*(∑ i ∈ V, imbalance V E i) = _
  rw [← e]
  ring

theorem Parts.sizes (t : Parts V E U W) (d : Narrow V E) : #(V \ U) = 4 ∧ #W = 5 := by
  have b := card_le_card (t.sub.trans t.support.sub)
  have e := d.dim
  have a : 129 ≤ 31*#(V \ U)+#W := by
    have z : 129 ≤ 31*(#(V \ U):ℝ)+#W := by linarith only [t.total d.size,d.lower]
    exact_mod_cast z
  have h : 31*#(V \ U)+#W < 130 := by
    have z : 31*(#(V \ U):ℝ)+#W < 130 := by linarith only [t.total d.size,d.cost,d.size]
    exact_mod_cast z
  omega

theorem Narrow.rim_eq (d : Narrow V E) : rim V E = 129/512 := by
  obtain ⟨U,W,t⟩ := d.parts
  obtain ⟨a,b⟩ := t.sizes d
  have v := t.total d.size
  rw [a,b] at v
  norm_num at v
  linarith only [v]


end Frankl.PairSecond
