module

public import Frankl.PairSmallRows

/-!
# Representing small failures by the same two sections
-/

@[expose] public section
namespace Frankl.PairAll
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability DenseFC FinerFC SharpFC QuarterFC PairFC PairGrid PairLimit PairClosure Restricted PairCore PairLimits PairOpt PairThree PairSharp PairMorphology PairUnique PairEnumeration PairFinite PairFour PairCounting

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}

variable {a b c d e h m t u v w x y z s T r : ℝ} {p q : α} {D R : CubeFamily α}
variable {f : α → ℝ} {k n m' : ℕ}
variable {L β : ℝ} {g : ℝ → ℝ}
variable {J C₀ : Finset α} {a₀ b₀ : α}
variable {E G : CubeFamily α} {g₀ : α → ℝ} {κ ℓ : ℝ}
variable {k₀ j₀ : α}
variable {r₀ c₀ q₀ : ℕ}

theorem small_required (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q) (a : A ⊆ V.powerset)
    (d : #V ≤ 4) (e : #A = peak #V) (fail : ¬FC (insert p (insert q V)) (together p q A)) :
    ∃ J ⊆ V, #J = min #V 2 ∧ A = smallRows V J := by
  have j : singles V A ⊆ V := filter_subset ..
  have s := contained a (no_empty pq fail)
  have k := card_le_card s
  have t := small_count j
  have b := first_five d
  have g := two_singles op oq pq fail
  have u := card_le_card j
  exact ⟨_,j,by omega,eq_of_subset_of_card_le s (by omega)⟩

lemma cheap (d : #V ≤ 4) (j : J ⊆ V) (k : #J = 2) :
    charge V J (touch V V) < 100*lack V (touch V V) := by
  have v := touch_cash (Subset.refl V) (fun _ => 1)
  rw [cash,dot,sum_const,nsmul_eq_mul] at v
  simp only [mul_one,entries] at v
  have s : bonusSum V J (touch V V) ≤ ∑ _ ∈ J, lack V (touch V V) :=
    sum_le_sum fun i h => space_max (touch_cut V V) i (j h)
  rw [sum_const,nsmul_eq_mul,k] at s
  have z : lack V (touch V V) = 1/2^#V := by rw [lack,touch_level (Subset.refl _),sub_sub_cancel]
  rw [z] at s
  rw [PairCore.charge,z,v]
  have u : (#V:ℝ)/2^#V ≤ 4/2^#V :=
    div_le_div_of_nonneg_right (by exact_mod_cast d) (by positivity)
  norm_num at s
  have w : (0:ℝ) < 1/2^#V := by positivity
  simp only [div_eq_mul_inv] at u w ⊢
  linarith only [u,s,w]

lemma gate_sub (h : i ∈ V) :
    gate i (V.erase i) J (touch (V.erase i) (V.erase i)) ⊆ smallRows V J := by
  intro X x
  rcases mem_union.mp x with a|a
  · obtain ⟨s,k,l,t⟩ := touch_iff.mp a
    refine small_iff.mpr ⟨s.trans (erase_subset ..),⟨k,t⟩,?_⟩
    rintro u rfl
    exact (mem_singleton.mp t) ▸ l
  obtain ⟨Y,y,rfl⟩ := mem_image.mp a
  obtain ⟨s,k,l,t⟩ := touch_iff.mp y
  refine small_iff.mpr ⟨insert_subset h (s.trans (erase_subset ..)),insert_nonempty ..,?_⟩
  intro u g
  have b : k = u := mem_singleton.mp (g ▸ mem_insert_of_mem t)
  have c : i = u := mem_singleton.mp (g ▸ mem_insert_self i Y)
  exact False.elim ((mem_erase.mp l).1 (b.trans c.symm))


end Frankl.PairAll
