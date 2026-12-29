module

public import Frankl.ColumnWeights

/-!
# A density certificate on a minimal set of columns
-/

@[expose] public section
namespace Frankl.DenseFC
open Finset LocalWeights StopEvents Classes SingleFace EdgeStability

variable {α : Type*} [DecidableEq α] {A B C H K P Q : CubeFamily α}
  {X Y Z U V S W : Finset α} {i j : α}


lemma subfamily (f : FC W Q) (w : W ⊆ V) (q : Q ⊆ P) : FC V P := by
  intro H c h
  obtain ⟨i,g,t⟩ := f _ c (q.trans h)
  exact ⟨i,w g,t⟩

lemma single_row (v : V.Nonempty) (s : #V ≤ 2) :
    FC V {V} := by
  have z : faceSize V ≤ 2 := by
    have w : 2^(#V-1) ≤ (2:ℕ)^1 := Nat.pow_le_pow_right (by decide) (by omega)
    unfold faceSize
    exact_mod_cast (show 2^(#V-1) ≤ (2:ℕ) by omega)
  refine sufficient (singleton_subset_iff.mpr (mem_powerset.mpr Subset.rfl)) ⟨?_,?_⟩ v
  · intro i hi
    have e : col {V} i = {V} := by
      ext X
      simp only [col,mem_filter,mem_singleton]
      exact ⟨And.left,fun h => ⟨h,h.symm ▸ hi⟩⟩
    rw [e,card_singleton,Nat.cast_one]
    linarith only [z]
  intro i hi j hj
  have h : V ∉ ((V.erase i).erase j).powerset := fun e =>
    notMem_erase i V (mem_of_mem_erase (mem_powerset.mp e hi))
  simp [h]
  linarith only [z]

lemma tiny (p : P ⊆ V.powerset) (n : 2 ≤ #V) (s : #V ≤ 3)
    (d : 7*2^#V ≤ 24*#P) : FC V P := by
  have r : ∃ X ∈ P, X.Nonempty ∧ #X ≤ 2 := by
    by_contra! b
    rcases (show #V = 2 ∨ #V = 3 by omega) with u|u
    · have e : P ⊆ {∅} := by
        intro X x
        apply mem_singleton.mpr
        by_contra h
        have := b X x (ne_empty_iff_nonempty.mp h)
        have := card_le_card (mem_powerset.mp (p x))
        omega
      have l := card_le_card e
      rw [card_singleton] at l
      rw [u] at d
      omega
    have e : P ⊆ {∅,V} := by
      intro X x
      by_cases h : X = ∅
      · simp [h]
      have := b X x (ne_empty_iff_nonempty.mp h)
      have g := eq_of_subset_of_card_le (mem_powerset.mp (p x)) (by omega)
      simp [g]
    have l := (card_le_card e).trans (card_insert_le ..)
    rw [card_singleton] at l
    rw [u] at d
    omega
  obtain ⟨X,x,v,h⟩ := r
  exact subfamily (single_row v h) (mem_powerset.mp (p x)) (singleton_subset_iff.mpr x)

/-- Sufficient for a certificate even if the rows do not form a union-closed family. -/
lemma core (p : P ⊆ V.powerset) (d : 7*2^#V ≤ 24*#P)
    (one : ∀ i ∈ V, 24*#(P ∩ (V.erase i).powerset) ≤ 7*2^#(V.erase i))
    (two : ∀ i ∈ V, ∀ j ∈ V.erase i,
      24*#(P ∩ ((V.erase i).erase j).powerset) ≤ 7*2^#((V.erase i).erase j)) :
    Marginals V P := by
  have e (i : α) (hi : i ∈ V) : 2^#V = 2^#(V.erase i)*2 := by
    rw [← pow_succ,card_erase_add_one hi]
  constructor
  · intro i hi
    have b := one i hi
    have f := col_size p i
    rw [e i hi] at d
    rw [size_erase hi]
    exact_mod_cast (show 7*2^#(V.erase i) ≤ 24*#(col P i) by omega)
  intro i hi j hj
  have b := two i hi j hj
  have w : (2:ℕ)^#(V.erase i) = 2^#((V.erase i).erase j)*2 := by
    rw [← pow_succ,card_erase_add_one hj]
  rw [e i hi,w] at d
  rw [size_erase hi]
  exact_mod_cast (show 7*2^#(V.erase i) + 16*#(P ∩ ((V.erase i).erase j).powerset) ≤
    16*#P by omega)


/-- A subset of two or more columns with internal density at least 7/24
forces an abundant column in every finite union-closed extension. -/
theorem density (n : 2 ≤ #V) (h : 7*2^#V ≤ 24*#(P ∩ V.powerset)) :
    FC V P := by
  let D := V.powerset.filter fun W => 2 ≤ #W ∧ 7*2^#W ≤ 24*#(P ∩ W.powerset)
  have v : V ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,n,h⟩
  obtain ⟨W,w,e⟩ := exists_min_image D card ⟨V,v⟩
  obtain ⟨s,m,d⟩ := mem_filter.mp w
  have t := mem_powerset.mp s
  refine subfamily (W:=W) (Q:=P ∩ W.powerset) ?_ t inter_subset_left
  by_cases b : #W ≤ 3
  · exact tiny inter_subset_right m b d
  have l (X) (x : X ⊆ W) (r : 2 ≤ #X) (z : #X < #W) :
      24*#(P ∩ W.powerset ∩ X.powerset) ≤ 7*2^#X := by
    rw [inter_assoc,inter_eq_right.mpr (powerset_mono.mpr x)]
    by_contra! g
    exact z.not_ge (e X (mem_filter.mpr ⟨mem_powerset.mpr (x.trans t),r,g.le⟩))
  refine sufficient inter_subset_right (core inter_subset_right d ?_ ?_)
    (card_pos.mp (by omega))
  · intro i hi
    have := card_erase_add_one hi
    exact l _ (erase_subset ..) (by omega) (by omega)
  intro i hi j hj
  have := card_erase_add_one hi
  have := card_erase_add_one hj
  exact l _ ((erase_subset ..).trans (erase_subset ..)) (by omega) (by omega)

theorem whole (p : P ⊆ V.powerset) (n : 2 ≤ #V) (h : 7*2^#V ≤ 24*#P) :
    FC V P := density n (by rwa [inter_eq_left.mpr p])

theorem sparse (f : ¬ FC V P) (n : 2 ≤ #V) :
    24*#(P ∩ V.powerset) < 7*2^#V := lt_of_not_ge (fun h => f (density n h))

end Frankl.DenseFC
