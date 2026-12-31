module

public import Frankl.PairSingletons

/-!
# The counting bound from the empty set and singletons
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

def smallRows (V J : Finset α) : CubeFamily α :=
  V.powerset.erase ∅ \ (V \ J).image fun i => {i}

lemma small_iff : X ∈ smallRows V J ↔ X ⊆ V ∧ X.Nonempty ∧ ∀ i, X = {i} → i ∈ J := by
  rw [smallRows,mem_sdiff,mem_erase,mem_powerset,ne_empty_iff_nonempty]
  constructor
  · rintro ⟨⟨h,x⟩,m⟩
    refine ⟨x,h,?_⟩
    rintro i rfl
    by_contra k
    exact m (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨singleton_subset_iff.mp x,k⟩,rfl⟩)
  rintro ⟨x,h,k⟩
  refine ⟨⟨h,x⟩,?_⟩
  intro a
  obtain ⟨i,b,e⟩ := mem_image.mp a
  exact (mem_sdiff.mp b).2 (k _ e.symm)

lemma small_fit (V J : Finset α) : smallRows V J ⊆ V.powerset :=
  fun _ x => mem_powerset.mpr (small_iff.mp x).1

lemma small_count (j : J ⊆ V) :
    #(smallRows V J) + 1 + #V = 2^#V + #J := by
  have a : ((V \ J).image fun i => ({i} : Finset α)) ⊆ V.powerset.erase ∅ := by
    intro X x
    obtain ⟨i,h,rfl⟩ := mem_image.mp x
    exact mem_erase.mpr ⟨by simp,mem_powerset.mpr (singleton_subset_iff.mpr (mem_sdiff.mp h).1)⟩
  have l := card_sdiff_add_card_eq_card a
  rw [card_image_of_injective _ (by intro i k e;simpa using e),card_sdiff_of_subset j,
    card_erase_of_mem (by simp),card_powerset] at l
  have h : 0 < 2^#V := by positivity
  unfold smallRows
  have c := card_le_card j
  omega

lemma contained (a : A ⊆ V.powerset) (b : ∅ ∉ A) : A ⊆ smallRows V (singles V A) := by
  intro X h
  have x := mem_powerset.mp (a h)
  refine small_iff.mpr ⟨x,ne_empty_iff_nonempty.mp (fun e => b (e ▸ h)),?_⟩
  rintro i rfl
  exact mem_filter.mpr ⟨singleton_subset_iff.mp x,h⟩

lemma first_five (h : n ≤ 4) :
    peak n + 1 + n = 2^n + min n 2 := by
  rcases le_or_gt n 2 with l|l
  · rw [PairSharp.maximum,tiny_floor l,min_eq_left l]
    have a : 0 < 2^n := by positivity
    omega
  rw [peak_small l (by omega)]
  rcases show n = 3 ∨ n = 4 by omega with rfl|rfl <;> decide


end Frankl.PairAll
