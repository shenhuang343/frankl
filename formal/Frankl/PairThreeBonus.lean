module

public import Frankl.PairThreePatterns

/-!
# How much the two other fixed weights improve an auxiliary test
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

noncomputable abbrev bonus (S U : Finset α) (E : CubeFamily α) :=
  ∑ i ∈ S \ U, imbalance S E i

lemma bonus_pos (d : Cut S E) (U : Finset α) : 0 ≤ bonus S U E :=
  sum_nonneg fun _ h => positive d.fit d.rises (mem_sdiff.mp h).1

lemma nested_low (u : U ⊆ S) (D : CubeFamily α) : face₀ U (face₀ S D) = face₀ U D := by
  ext Y
  simp only [mem_face₀]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.trans u,h.2⟩⟩

lemma two_low (u : U ⊆ S) (e : S \ U = {j,k₀}) (h : j ≠ k₀) (d : Cut S E) :
    lack U (face₀ U E) ≤ lack S E+imbalance S E j+2*imbalance S E k₀ := by
  have gj : j ∈ S \ U := by rw [e];simp
  have gk : k₀ ∈ S \ U := by rw [e];simp
  obtain ⟨hj,oj⟩ := mem_sdiff.mp gj
  obtain ⟨hk,ok⟩ := mem_sdiff.mp gk
  have k := mem_erase.mpr ⟨Ne.symm h,hk⟩
  have v : U ⊆ S.erase j := subset_erase.mpr ⟨u,oj⟩
  have r : (S.erase j).erase k₀ = U := by
    refine Subset.antisymm ?_ (subset_erase.mpr ⟨v,ok⟩)
    intro i hi
    obtain ⟨a,b⟩ := mem_erase.mp hi
    obtain ⟨l,m⟩ := mem_erase.mp b
    by_contra t
    have z : i ∈ S \ U := mem_sdiff.mpr ⟨m,t⟩
    rw [e] at z
    simp [a,l] at z
  have y := split_low d hj
  have z := split_high d hj
  have a := (sections y.fit k).1
  rw [r,nested_low v,(sections d.fit hj).1] at a
  have t : 0 ≤ imbalance (S.erase j) (face₁ j (S.erase j) E) k₀ :=
    positive z.fit z.rises k
  linarith only [a,split_direction d.fit hj k,t]

theorem ratio_two (u : U ⊆ S) (h : #(S \ U) = 2) (d : Cut S E) :
    lack U (face₀ U E) ≤ lack S E+3/2*bonus S U E ∧ lack U (face₀ U E) ≤ 4*lack S E := by
  obtain ⟨j,k,o,v⟩ := card_eq_two.mp h
  have e : S \ U = {k,j} := by rw [v,pair_comm]
  have a := two_low u v o d
  have b := two_low u e (Ne.symm o) d
  have gj : j ∈ S \ U := by rw [v];simp
  have gk : k ∈ S \ U := by rw [v];simp
  unfold bonus
  rw [v,sum_pair o]
  refine ⟨by linarith only [a,b],?_⟩
  have x : imbalance S E j ≤ lack S E := space_max d j (mem_sdiff.mp gj).1
  have y : imbalance S E k ≤ lack S E := space_max d k (mem_sdiff.mp gk).1
  linarith only [a,x,y]


end Frankl.PairThree
