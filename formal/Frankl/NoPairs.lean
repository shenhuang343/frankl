module

public import Frankl.RaySums

/-!
# Divisibility obstructions without genuine pairs
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {n : ℕ}

def pureScale (s t : ℕ) := 2^(s + min t 2 - 1)

lemma no_pairs (h : Eligible V P) (u : pairCount V P = 0) :
    free V P = covered P := by
  have a : ¬(twinsOf V P).Nonempty := fun x => by
    have := (pairs_positive h).mpr x
    omega
  simpa [not_nonempty_iff_eq_empty.mp a] using twins_split V P

lemma single_divisor (f : Universal V P n) :
    2^(#(free V P)-1) ∣ n := by
  rcases (free V P).eq_empty_or_nonempty with w|⟨i,u⟩
  · simp [w]
  obtain ⟨H,c,e,b⟩ := f _ (admissible_unit P i)
  have s : P ⊆ H := e ▸ inter_subset_left
  have a : ∀ j ∈ (free V P).erase i, ({j} : Finset α) ∈ H := fun _ t =>
    s (mem_filter.mp (mem_erase.mp t).2).2
  have r : AtMostHalf ((free V P).erase i) H := by
    intro j t
    obtain ⟨l,g⟩ := mem_erase.mp t
    have x := b j (mem_filter.mp g).1
    simp [unitAt,l,bias] at x
    omega
  obtain ⟨B,_,t⟩ := singleton_factor c a r
  have k := t i (by simp)
  rw [card_erase_of_mem u,b _ (mem_filter.mp u).1] at k
  simp [unitAt] at k
  have d : ((2:ℤ)^(#(free V P)-1)) ∣ n := ⟨_,k⟩
  exact_mod_cast d

lemma outside_grid (f : Universal V P n) (u : i ∈ rest V P) :
    OnGrid V P (fun l => (n:ℤ)*unitAt i l) := by
  apply grid_required (f _ (admissible_unit P i))
  intro l hl
  have t : l ≠ i := fun v => (mem_sdiff.mp u).2 (v ▸ hl)
  simp [unitAt,t]

lemma outside_divisor (f : Universal V P n) (u : i ∈ rest V P) :
    2^#(free V P) ∣ n := by
  obtain ⟨w,t⟩ := outside_grid f u
  obtain ⟨r,e⟩ := t i u
  simp [unitAt,factor] at e
  have d : ((2:ℤ)^#(free V P)) ∣ n := ⟨_,e⟩
  exact_mod_cast d

lemma outside_twice (f : Universal V P n) (u : i ∈ rest V P) (v : j ∈ rest V P) (a : i ≠ j) :
    2^(#(free V P)+1) ∣ n := by
  obtain ⟨w,t⟩ := outside_grid f u
  obtain ⟨r,e⟩ := t i u
  obtain ⟨s,g⟩ := t j v
  simp [unitAt] at e
  simp only [unitAt,ite_eq_right a.symm,mul_zero] at g
  have d : ((2:ℤ)^(#(free V P)+1)) ∣ n := by
    refine ⟨r-s,?_⟩
    rw [pow_succ',← factor,e]
    linear_combination -g
  exact_mod_cast d



theorem pure_needed (f : Universal V P n) : pureScale #(free V P) #(rest V P) ∣ n := by
  rcases (rest V P).eq_empty_or_nonempty with e|⟨i,u⟩
  · simpa [pureScale,e] using single_divisor f
  by_cases t : #(rest V P) = 1
  · simpa [pureScale,t] using outside_divisor f u
  have a : 0 < #(rest V P) := card_pos.mpr ⟨i,u⟩
  obtain ⟨j,v,k,w,b⟩ := one_lt_card.mp (show 1 < #(rest V P) by omega)
  rw [pureScale,show min #(rest V P) 2 = 2 by omega,show #(free V P)+2-1 =
    #(free V P)+1 by omega]
  exact outside_twice f v w b

lemma pure_free (s t : ℕ) : 2^(s-1) ∣ pureScale s t :=
  pow_dvd_pow _ (by omega)

lemma pure_grid (d : pureScale #(free V P) #(rest V P) ∣ n) (z : α → ℤ) :
    OnGrid V P (fun i => (n:ℤ)*z i) := by
  by_cases t : 1 < #(rest V P)
  · apply grid_scaled
    rw [pureScale,min_eq_right t,show #(free V P)+2-1 = #(free V P)+1 by omega,pow_succ'] at d
    unfold factor
    exact_mod_cast d
  rcases (rest V P).eq_empty_or_nonempty with a|⟨i,u⟩
  · exact ⟨0,by simp [a]⟩
  have p := card_pos.mpr (show (rest V P).Nonempty from ⟨i,u⟩)
  have v : #(rest V P) = 1 := by omega
  simp only [pureScale,v,show min 1 2 = (1:ℕ) by decide,Nat.add_sub_cancel] at d
  obtain ⟨m,e⟩ := d
  refine ⟨m*z i,fun j b => ⟨0,?_⟩⟩
  have q : j = i := by
    by_contra l
    exact t (one_lt_card.mpr ⟨j,b,i,u,l⟩)
  subst j
  simp [e,factor,mul_assoc]


end Frankl.UniversalFC
