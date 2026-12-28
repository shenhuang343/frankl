module
public import Frankl.ZeroEvent

/-!
# Internal rows and the all-zero test

The selected coordinates have maximal, distinct incidence columns.
Two such coordinates suffice to rule out any marked row in the
internal restriction, making the ordinary row slack available.
-/

@[expose] public section
noncomputable section
namespace Frankl.ZeroTrace
open Finset ZeroEvent

variable {α : Type*} [DecidableEq α] {𝓕 : Finset (Finset α)}
  {ν : Finset α → ℝ} {I V X : Finset α} {i j : α}

def inside (𝓕 : Finset (Finset α)) (V : Finset α) :=
  𝓕.filter (fun X => X ⊆ V)

def mark (𝓕 : Finset (Finset α)) (i : α) :=
  (𝓕.filter (fun X => i ∉ X)).biUnion id

def active (𝓕 : Finset (Finset α)) (j : α) :=
  ∀ i : α, i ≠ j → ∃ X ∈ 𝓕, j ∈ X ∧ i ∉ X

lemma mark_mem (hj : active 𝓕 j) (h : i ≠ j) : j ∈ mark 𝓕 i := by
  obtain ⟨Y,hf,y,z⟩ := hj i h
  exact mem_biUnion.mpr ⟨Y,mem_filter.mpr ⟨hf,z⟩,y⟩

lemma avoids (hd : Disjoint V I) : inside 𝓕 V ⊆ avoid 𝓕 I := by
  intro X h
  obtain ⟨hx,s⟩ := mem_filter.mp h
  exact mem_avoid.mpr ⟨hx,Disjoint.mono_left s hd⟩

lemma ordinary (hd : Disjoint V I) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (ha : active 𝓕 i) (hb : active 𝓕 j) (hx : X ∈ inside 𝓕 V) :
    ∀ l, X ≠ mark 𝓕 l := by
  have t := (mem_avoid.mp (avoids hd hx)).2
  intro l hl
  subst X
  by_cases h : l = i
  · subst l
    exact disjoint_left.mp t (mark_mem hb hij) hj
  · exact disjoint_left.mp t (mark_mem ha h) hi

lemma no_top (hd : Disjoint V I) (hi : i ∈ I) (h : X ∈ inside 𝓕 V) : i ∉ X :=
  fun hx => disjoint_left.mp (mem_avoid.mp (avoids hd h)).2 hx hi

lemma erase_avoid (hd : Disjoint V I) :
    (inside 𝓕 V).erase ∅ ⊆ (avoid 𝓕 I).erase ∅ := by
  intro X h
  obtain ⟨hx,s⟩ := mem_erase.mp h
  exact mem_erase.mpr ⟨hx,avoids hd s⟩

lemma count {n : ℕ} (he : ∅ ∈ 𝓕) (hn : n+1 ≤ (inside 𝓕 V).card) :
    n ≤ ((inside 𝓕 V).erase ∅).card := by
  have u : (∅ : Finset α) ∈ inside 𝓕 V := mem_filter.mpr ⟨he,empty_subset V⟩
  rw [card_erase_of_mem u]
  exact Nat.le_sub_one_of_lt hn

/-- The counting certificate supplies hn. The scalar mesh supplies hl. -/
theorem exclusion {x m M s v t b L : ℝ} {n : ℕ} {Y G : Finset α → ℝ}
    (hc : ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, A ∪ B ∈ 𝓕)
    (he : ∅ ∈ 𝓕) (hν : ∀ A ∈ 𝓕, 0 ≤ ν A)
    (hd : Disjoint V I) (hi : i ∈ I) (hj : j ∈ I)
    (hij : i ≠ j) (ha : active 𝓕 i) (hb : active 𝓕 j)
    (hn : n+1 ≤ (inside 𝓕 V).card)
    (hm : 0 < m) (hM : m ≤ M) (hs : 0 ≤ s) (hz : s*ν ∅ = L)
    (hx : ∑ A ∈ avoid 𝓕 I, ν A ≤ x)
    (hv : 0 ≤ v) (ht : 0 ≤ t) (hb' : 0 ≤ b)
    (hY : ∀ A ∈ 𝓕.erase ∅, 0 < Y A) (hG : ∀ A ∈ 𝓕.erase ∅, 0 ≤ G A)
    (hl : ∀ A ∈ 𝓕, A ≠ ∅ → i ∉ A → (∀ l, A ≠ mark 𝓕 l) →
      b ≤ Y A+G A+t*(s*ν A)) :
    (1-Real.exp (-v))*(n*b-t*(s*x-L))-v*(M*x^2) ≤
      m*(∑ A ∈ 𝓕.erase ∅, (loss (output 𝓕 ν A) (Y A/m)+G A/m)) := by
  refine certificate hc he hν (erase_avoid hd) (count he hn) hm hM hs hz hx hv ht hb' hY hG ?_
  intro A h
  obtain ⟨u,a⟩ := mem_erase.mp h
  exact hl A (mem_filter.mp a).1 u (no_top hd hi a) (ordinary hd hi hj hij ha hb a)

end Frankl.ZeroTrace
