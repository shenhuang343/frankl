module

public import Frankl.PairSlacks

/-!
# Arithmetic restrictions when only one pair has positive excess
-/

@[expose] public section
namespace Frankl.UniversalFC
open Finset LocalWeights StopEvents SingleFace EqualFaces AtomFC Restricted SmallExtension SignedFC NeutralFC

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


variable {z : α → ℤ} {n : ℕ}

def pairCount (V : Finset α) (P : CubeFamily α) := #(twinsOf V P)/2

def Admissible (P : CubeFamily α) (z : α → ℤ) := ∀ i j, Mate P i j → 0 ≤ z i + z j

def Universal (V : Finset α) (P : CubeFamily α) (n : ℕ) :=
  ∀ z : α → ℤ, Admissible P z → Attains V P (fun i => (n:ℤ)*z i)

lemma admissible_unit (P : CubeFamily α) (i : α) : Admissible P (unitAt i) := by
  intro k l _
  unfold unitAt
  split_ifs <;> norm_num

lemma admissible_needed (e : Attains V P z) (p : P ⊆ V.powerset) : Admissible P z := by
  obtain ⟨H,c,u,g⟩ := e
  intro i j m
  rw [← g i (covered_sub p m.first),← g j (covered_sub p m.symm.first)]
  exact slack_nonneg c ((show P ⊆ H from u ▸ inter_subset_left) m.1)

lemma free_complement (w : U ⊆ twinsOf V P) :
    free V P ⊆ covered P \ U := fun _ hi => mem_sdiff.mpr
  ⟨free_covered V P hi,fun k => (mem_sdiff.mp (w k)).2 hi⟩

lemma after_pair (u : ({i,j} : Finset α) ⊆ twinsOf V P) (e : i ≠ j) :
    #((covered P \ {i,j}) \ free V P)/2 - 1 = pairCount V P - 2 := by
  have t : (covered P \ {i,j}) \ free V P = twinsOf V P \ {i,j} := by
    rw [twinsOf,sdiff_sdiff_left,sdiff_sdiff_left,union_comm]
  rw [t,pairCount,half_sub_pair u e]
  omega

theorem single_pair_sum (h : Eligible V P) (m : Mate P i j) (e : i ≠ j)
    (w : Attains V P z)
    (a : ∀ l ∈ covered P \ {i,j}, ∀ k, Mate P l k → z l + z k = 0) :
    ∃ x, Coins (pairCount V P - 2) x ∧ z i + z j = (2*factor V P)*(x:ℤ) := by
  obtain ⟨H,c,g,b⟩ := w
  have s : P ⊆ H := g ▸ inter_subset_left
  have d := h.criterion.1
  have t : Toggle P (covered P \ {i,j}) H := by
    apply toggle_if_tight c s
    intro l u k v
    rw [b _ (h.core.1 v.first),b _ (h.core.1 v.symm.first)]
    exact a _ u k v
  have p := (covered_paired P).remove (pair_paired d m)
  have u := pair_twins m e V
  have v := count_difference h (t.absent_side p disjoint_sdiff.symm)
    (t.drop_side p disjoint_sdiff.symm) (absent_sub H {i,j}) p (free_complement u) sdiff_subset
  rw [after_pair u e] at v
  obtain ⟨x,l,y⟩ := v
  refine ⟨x,l,?_⟩
  rw [← b _ (h.core.1 m.first),← b _ (h.core.1 m.symm.first),slack_eq c (s m.1),y,factor]
  push_cast
  ring



lemma pairs_positive (h : Eligible V P) : 0 < pairCount V P ↔ (twinsOf V P).Nonempty := by
  rw [← card_pos,pairCount]
  have := twins_even h (twins_paired h.criterion.1 V) Subset.rfl
  omega

lemma some_pair (h : Eligible V P) (p : 0 < pairCount V P) :
    ∃ i j, Mate P i j ∧ i ≠ j ∧ ({i,j} : Finset α) ⊆ twinsOf V P :=
  pick_pair h (twins_paired h.criterion.1 V) Subset.rfl ((pairs_positive h).mp p)

theorem pair_needed (h : Eligible V P) (p : 0 < pairCount V P) (u : Universal V P n) :
    Multiple (2*2^#(free V P)) (pairCount V P-2) n := by
  obtain ⟨i,j,m,e,_⟩ := some_pair h p
  have b := u _ (admissible_unit P i)
  have f (l) (a : l ∈ covered P \ {i,j}) (k) (t : Mate P l k) :
      (n:ℤ)*unitAt i l + (n:ℤ)*unitAt i k = 0 := by
    have w := (mem_sdiff.mp a).2
    have r : l ≠ i := by rintro rfl;exact w (mem_insert_self ..)
    have s : k ≠ i := by
      rintro rfl
      exact w (mem_insert_of_mem (mem_singleton.mpr (t.symm.unique h.criterion.1 m)))
    simp [unitAt,r,s]
  obtain ⟨x,c,y⟩ := single_pair_sum h m e b f
  refine ⟨x,c,?_⟩
  simp [unitAt,e.symm,factor] at y
  exact_mod_cast y


end Frankl.UniversalFC
