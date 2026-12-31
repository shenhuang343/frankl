module

public import Frankl.PairFourChoice

/-!
# An upper bound on other omissions when three directions are fixed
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

lemma combined_bound (w : Case V A f D U) (m : i ∈ V) (d : Side V A i E)
    (h : j ∈ V.erase i) :
    missed V A j + (lack (V.erase i) (face₀ (V.erase i) D) +
      lack (V.erase i) E)/2 ≤ 5/16 := by
  have s := split_low w.cut m
  have fit := stack_fit i s.fit d.cut.fit
  have e := split_lack (notMem_erase i V) s.fit d.cut.fit
  rw [insert_erase m] at fit e
  have a : A ⊆ stack i (face₀ (V.erase i) D) E :=
    (reassemble w.fit m).le.trans
      (union_subset_union (low_face_mono _ w.above) (image_mono _ d.contains))
  have g : 0 ≤ imbalance V (stack i (face₀ (V.erase i) D) E) j := by
    unfold imbalance QuarterFC.direction
    apply div_nonneg _ (by positivity)
    rw [other_mark (notMem_erase i V) s.fit d.cut.fit j h]
    exact add_nonneg (mark_nonneg s.fit s.rises h) (mark_nonneg d.cut.fit d.cut.rises h)
  have y := mem_of_mem_erase h
  have v := lack_mono (V.erase j) (low_face_mono (V.erase j) a)
  linarith only [lower_total w.fit y,w.allowance,(sections fit y).1,v,e,g]

lemma cap_from_side (w : Case V A f D U) (l : lack V D = 1/8) (h : i ∈ V \ U)
    (d : Side V A i E) (q : 1/16 ≤ b)
    (u : 5/16-(1/4+lack (V.erase i) E)/2 ≤ b) : Capped V A b := by
  intro j hj
  by_cases a : j = i
  · subst j
    linarith only [w.fixed h,l,q]
  have m := (mem_sdiff.mp h).1
  have v := combined_bound w m d (mem_erase.mpr ⟨a,hj⟩)
  linarith only [v,(sections w.cut.fit m).1,w.support.fixed i h,l,u]

theorem promote (w : Case V A f D U) (l : lack V D = 1/8) (h : i ∈ V \ U)
    (d : Tight V A f i E) (r : f i < 25) : ∀ j ∈ V, 47/2 ≤ f j := by
  have p := d.large r w.min22 steep22
  have a : Capped V A (171/1000) :=
    cap_from_side w l h d.toSide (by norm_num) (by linarith only [p])
  have y := d.large r (w.weights.floor a floor23) steep23
  have z := cut_scaled d.cut (upper_size w (mem_sdiff.mp h).1)
  obtain ⟨k,_,b,_⟩ := z
  norm_num at b
  have j : (13:ℝ) < k := by linarith only [b,y]
  have e : (14:ℝ) ≤ k := by exact_mod_cast (show 13 < k by exact_mod_cast j)
  have t : Capped V A (9/56) :=
    cap_from_side w l h d.toSide (by norm_num) (by linarith only [b,e])
  exact w.weights.floor t floor47


end Frankl.PairFour
