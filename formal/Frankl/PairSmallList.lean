module

public import Frankl.PairSmallModel

/-!
# Counting the first five cases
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

def smallList (V : Finset α) :=
  (powersetCard (min #V 2) V).image (smallRows V)

lemma small_singles (h : J ⊆ V) : singles V (smallRows V J) = J := by
  ext i
  rw [singles,mem_filter,small_iff]
  constructor
  · exact fun k => k.2.2.2 i rfl
  intro a
  refine ⟨h a,singleton_subset_iff.mpr (h a),singleton_nonempty _,?_⟩
  intro k e
  have g : i = k := by simpa using e
  exact g ▸ a

theorem small_number (V : Finset α) : #(smallList V) = (#V).choose (min #V 2) := by
  have h : Set.InjOn (smallRows V) (powersetCard (min #V 2) V) := by
    intro J j K k e
    rw [← small_singles (mem_powersetCard.mp j).1,← small_singles (mem_powersetCard.mp k).1,e]
  rw [smallList,card_image_of_injOn h,card_powersetCard]

theorem small_list_iff [Infinite α] (op : p ∉ V) (oq : q ∉ V) (pq : p ≠ q)
    (d : #V ≤ 4) :
    A ∈ smallList V ↔ A ⊆ V.powerset ∧ #A = peak #V ∧
      ¬FC (insert p (insert q V)) (together p q A) := by
  rw [small_class op oq pq d,smallList,mem_image]
  simp only [mem_powersetCard, and_assoc]
  exact exists_congr (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => eq_comm)))

lemma small_closed (V J : Finset α) : Joined (smallRows V J) := by
  intro X x Y y
  obtain ⟨l,a,b⟩ := small_iff.mp x
  have s := small_iff.mp y
  refine small_iff.mpr ⟨union_subset l s.1,a.mono subset_union_left,?_⟩
  intro i g
  have e : X ⊆ {i} := g ▸ (subset_union_left : X ⊆ X ∪ Y)
  exact b _ (eq_of_subset_of_card_le e (by rw [card_singleton];exact card_pos.mpr a))


end Frankl.PairAll
