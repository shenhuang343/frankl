module

public import Frankl.PairSmallGate

/-!
# The extremal examples in dimensions zero through four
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

lemma small_peak (d : #V ≤ 4) (j : J ⊆ V) (k : #J = min #V 2) :
    #(smallRows V J) = peak #V := by
  have c := small_count j
  have a := first_five d
  omega

lemma small_model (l : 3 ≤ #V) (d : #V ≤ 4) (j : J ⊆ V) (k : #J = 2) :
    Model V (smallRows V J) := by
  obtain ⟨i,h⟩ := card_pos.mp (show 0 < #(V \ J) by rw [card_sdiff_of_subset j];omega)
  obtain ⟨v,b⟩ := mem_sdiff.mp h
  have u : J ⊆ V.erase i := subset_erase.mpr ⟨j,b⟩
  have f : #(V.erase i) = 2 ∨ #(V.erase i) = 3 := by rw [card_erase_of_mem v];omega
  have t : first #(V.erase i) = 1 := by
    rcases f with y|y <;> rw [y] <;> decide +kernel
  have x : Model V (gate i (V.erase i) J (touch (V.erase i) (V.erase i))) := by
    refine ⟨i,v,J,u,k,_,touch_cut ..,?_,cheap (by omega) u k,rfl⟩
    rw [t,card_sdiff_of_subset (touch_cut ..).fit,card_powerset]
    have a := touch_size (Subset.refl (V.erase i))
    simp at a
    omega
  have e := eq_of_subset_of_card_le (gate_sub (J:=J) v)
    ((small_peak d j (by omega)).trans x.cardinality.symm).le
  exact e ▸ x

theorem small_failure [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (d : #V ≤ 4) (j : J ⊆ V) (k : #J = min #V 2) :
    ¬FC (insert p (insert q V)) (together p q (smallRows V J)) := by
  rcases le_or_gt 3 #V with l|l
  · exact (small_model l d j (by omega)).fails op oq pq
  apply short_transversal op oq pq (Subset.refl V) (by omega)
  intro X x
  obtain ⟨s,⟨i,h⟩,_⟩ := small_iff.mp x
  exact touch_iff.mpr ⟨s,i,s h,h⟩

theorem small_class [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (d : #V ≤ 4) :
    A ⊆ V.powerset ∧ #A = peak #V ∧ ¬FC (insert p (insert q V)) (together p q A) ↔
      ∃ J ⊆ V, #J = min #V 2 ∧ A = smallRows V J := by
  refine ⟨fun h => small_required op oq pq h.1 d h.2.1 h.2.2,?_⟩
  rintro ⟨J,j,k,rfl⟩
  exact ⟨small_fit ..,small_peak d j k,small_failure op oq pq d j k⟩


end Frankl.PairAll
